import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! # Propagation across an interval by bounded positive steps

A predicate which propagates across every sufficiently short forward step
propagates across the whole interval. No regularity of the predicate is needed.
-/

namespace ExtendibilityPaper.Geometry.PositiveStepPropagation

open Set

/-- Finite equal subdivisions propagate an arbitrary predicate across a real
interval, using only steps of length at most the prescribed positive bound. -/
theorem propagate {P : ℝ → Prop} {v w δ : ℝ}
    (hvw : v ≤ w) (hδ : 0 < δ) (hPv : P v)
    (hstep : ∀ a ∈ Icc v w, ∀ b ∈ Icc v w,
      a ≤ b → b - a ≤ δ → P a → P b) : P w := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((w - v) / δ)
  let n : ℕ := N + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  let step : ℝ := (w - v) / (n : ℝ)
  have hs0 : 0 ≤ step := div_nonneg (sub_nonneg.mpr hvw) hn.le
  have hend : (n : ℝ) * step = w - v := by
    dsimp [step]
    exact mul_div_cancel₀ _ (ne_of_gt hn)
  have hsδ : step ≤ δ := by
    have hlen := (div_lt_iff₀ hδ).mp hN
    change (w - v) / (n : ℝ) ≤ δ
    apply (div_le_iff₀ hn).mpr
    dsimp [n]
    push_cast
    nlinarith
  have hmem (k : ℕ) (hk : k ≤ n) : v + (k : ℝ) * step ∈ Icc v w := by
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hmul := mul_le_mul_of_nonneg_right hk' hs0
    rw [hend] at hmul
    constructor
    · have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hs0
      linarith
    · linarith
  have hP : ∀ k : ℕ, k ≤ n → P (v + (k : ℝ) * step) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using hPv
    | succ k ih =>
        intro hk
        have hkn : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
        apply hstep _ (hmem k hkn) _ (hmem (k + 1) hk) ?_ ?_ (ih hkn)
        · push_cast
          nlinarith
        · push_cast
          nlinarith
  have hf := hP n le_rfl
  simpa only [hend, add_sub_cancel] using hf

end ExtendibilityPaper.Geometry.PositiveStepPropagation

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.PositiveStepPropagation.propagate
  unless (← getEnv).contains decl do
    throwError "Missing declaration: {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
