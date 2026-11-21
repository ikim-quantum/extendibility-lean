import ExtendibilityPaper.Geometry.TameGrowthPasses

/-!
# Finite round growth from a strict reference seed

The initial pass starts one positive step inside the reference radius.
Subsequent passes use radii no larger than the requested target. A minimal
stopping index bounds every reference patch without an artificial overshoot
assumption; the final permitted shrinking produces the exact target region.
-/

noncomputable section
namespace ExtendibilityPaper.Geometry

namespace Circuit

/-- Shrinking the last output is permitted for every nonempty circuit. -/
theorem Transforms.mono_target {X : Type*} {C : Circuit X} {Y Z Z' : Set X}
    (h : C.Transforms Y Z) (hne : C ≠ []) (hZ : Z' ⊆ Z) : C.Transforms Y Z' := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons L C Y W Z hstep htail ih =>
    cases C with
    | nil =>
      cases htail
      exact .cons (hstep.mono subset_rfl hZ) (.nil _)
    | cons K C => exact .cons hstep (ih (by simp) hZ)

/-- Concatenate the initial strict-seed pass and finitely many ordinary
passes, each based at a radius between the reference and the target. -/
theorem exists_round_growth {X : Type*} (region : ℝ → Set X)
    (hregion : Monotone region) (P : Gate X → Prop)
    {r target step : ℝ} {m : ℕ} (hm : 0 < m) (hstep : 0 < step)
    (_hrtarget : r ≤ target)
    (hfirst : ∃ C : Circuit X, C.length = m ∧ C.Transforms (region (r-step)) (region r) ∧
      ∀ L ∈ C, ∀ j, P (L.gate j))
    (hgrow : ∀ S, r ≤ S → S ≤ target →
      ∃ C : Circuit X, C.length = m ∧ C.Transforms (region S) (region (S+step)) ∧
        ∀ L ∈ C, ∀ j, P (L.gate j)) :
    ∃ C : Circuit X, 0 < C.length ∧ C.Transforms (region (r-step)) (region target) ∧
      ∀ L ∈ C, ∀ j, P (L.gate j) := by
  classical
  have hreach : ∃ n : ℕ, target ≤ r+(n : ℝ)*step := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((target-r)/step)
    refine ⟨n,?_⟩
    have hmul := (div_lt_iff₀ hstep).mp hn
    linarith
  let n := Nat.find hreach
  have hfinal : target ≤ r+(n : ℝ)*step := Nat.find_spec hreach
  have hbefore (k : ℕ) (hk : k < n) : r+(k : ℝ)*step < target :=
    lt_of_not_ge (Nat.find_min hreach hk)
  let Y : ℕ → Set X := fun k => region (r-step+(k : ℝ)*step)
  have hpasses (k : Fin (n+1)) : ∃ C : Circuit X,
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
      ∀ L ∈ C, ∀ j, P (L.gate j) := by
    by_cases hk : k.val = 0
    · simpa only [Y,hk,Nat.cast_zero,zero_mul,add_zero,Nat.zero_add,Nat.cast_one,
        one_mul,sub_add_cancel] using hfirst
    · let j := k.val-1
      have hj : j < n := by dsimp [j]; omega
      have hkEq : k.val = j+1 := by dsimp [j]; omega
      have hlow : r ≤ r+(j : ℝ)*step := le_add_of_nonneg_right (by positivity)
      obtain ⟨C,hlen,hrun,hP⟩ := hgrow _ hlow (hbefore j hj).le
      refine ⟨C,hlen,?_,hP⟩
      convert hrun using 1 <;> simp only [Y,hkEq,Nat.cast_add,Nat.cast_one] <;> congr 1 <;> ring
  obtain ⟨C,hlen,hrun,hP⟩ := exists_passes_with_property Y (n+1) m P hpasses
  have hpositive : 0 < C.length := by rw [hlen]; exact Nat.mul_pos (by omega) hm
  refine ⟨C,hpositive,?_,hP⟩
  have hne : C ≠ [] := by intro h; simp [h] at hpositive
  have hout : region target ⊆ Y (n+1) := by
    apply hregion
    push_cast
    nlinarith
  have hrun' := hrun.mono_target hne hout
  simpa only [Y,Nat.cast_zero,zero_mul,add_zero] using hrun'

end Circuit
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Circuit.Transforms.mono_target,
      ``ExtendibilityPaper.Geometry.Circuit.exists_round_growth] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
