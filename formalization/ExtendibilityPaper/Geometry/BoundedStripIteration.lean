import ExtendibilityPaper.Geometry.TameGrowthPasses

/-! # Finite growth without leaving the permitted width interval

Only passes ending at widths in `[low, high]` are used. The last width is
clipped to `high`; its supplied smaller input is enlarged to the preceding
region using the proved nonempty-circuit source monotonicity rule.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry.Circuit

/-- Concatenate actual passes at clipped widths. The layer count remains
an exact multiple of the supplied pass depth, with zero passes when the
requested endpoints coincide. -/
theorem exists_bounded_strip_growth_with_length {X : Type*}
    (region : ℝ → Set X) (hregion : Monotone region) (P : Gate X → Prop)
    {low high step : ℝ} {m : ℕ} (hlh : low ≤ high) (hstep : 0 < step) (hm : 0 < m)
    (hpass : ∀ w, low ≤ w → w ≤ high →
      ∃ C : Circuit X, C.length = m ∧
        C.Transforms (region (w-step)) (region w) ∧ ∀ L ∈ C, ∀ j, P (L.gate j)) :
    ∃ n : ℕ, ∃ C : Circuit X, C.length = n*m ∧
      (n = 0 ↔ low = high) ∧ C.Transforms (region low) (region high) ∧
      ∀ L ∈ C, ∀ j, P (L.gate j) := by
  classical
  have hreach : ∃ n : ℕ, high ≤ low+(n : ℝ)*step := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((high-low)/step)
    refine ⟨n,?_⟩
    have := (div_lt_iff₀ hstep).mp hn
    linarith
  let n := Nat.find hreach
  have hfinal : high ≤ low+(n : ℝ)*step := Nat.find_spec hreach
  have hnzero : n = 0 ↔ low = high := by
    constructor
    · intro hn
      rw [hn] at hfinal
      simp only [Nat.cast_zero,zero_mul,add_zero] at hfinal
      exact le_antisymm hlh hfinal
    · intro he
      apply Nat.eq_zero_of_le_zero
      apply Nat.find_min'
      simpa only [Nat.cast_zero,zero_mul,add_zero] using he.ge
  let width : ℕ → ℝ := fun k => min high (low+(k : ℝ)*step)
  have hlow (k : ℕ) : low ≤ width k :=
    le_min hlh (le_add_of_nonneg_right (by positivity))
  have hhigh (k : ℕ) : width k ≤ high := min_le_left _ _
  have hprev (k : ℕ) : width (k+1)-step ≤ width k := by
    apply le_min
    · exact (sub_le_self _ hstep.le).trans (hhigh (k+1))
    · have hb : width (k+1) ≤ low+((k+1 : ℕ) : ℝ)*step := min_le_right _ _
      push_cast at hb
      nlinarith
  let Y : ℕ → Set X := fun k => region (width k)
  have hp (k : Fin n) : ∃ C : Circuit X,
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
        ∀ L ∈ C, ∀ j, P (L.gate j) := by
    obtain ⟨C,hlen,hrun,hP⟩ := hpass (width (k.val+1)) (hlow _) (hhigh _)
    have hne : C ≠ [] := by
      intro he
      have : m = 0 := by simpa only [he,List.length_nil] using hlen.symm
      omega
    exact ⟨C,hlen,hrun.mono_source hne (hregion (hprev k.val)),hP⟩
  obtain ⟨C,hlen,hrun,hP⟩ := exists_passes_with_property Y n m P hp
  refine ⟨n,C,hlen,hnzero,?_,hP⟩
  simpa only [Y,width,Nat.cast_zero,zero_mul,add_zero,min_eq_right hlh,
    min_eq_left hfinal] using hrun

/-- Bounded-width circuit assembly, with all gate provenance retained.
No pass below `low` or above `high` is requested. -/
theorem exists_bounded_strip_growth {X : Type*}
    (region : ℝ → Set X) (hregion : Monotone region) (P : Gate X → Prop)
    {low high step : ℝ} {m : ℕ} (hlh : low ≤ high) (hstep : 0 < step) (hm : 0 < m)
    (hpass : ∀ w, low ≤ w → w ≤ high →
      ∃ C : Circuit X, C.length = m ∧
        C.Transforms (region (w-step)) (region w) ∧ ∀ L ∈ C, ∀ j, P (L.gate j)) :
    ∃ C : Circuit X, C.Transforms (region low) (region high) ∧
      ∀ L ∈ C, ∀ j, P (L.gate j) := by
  obtain ⟨n,C,_,_,hC,hP⟩ :=
    exists_bounded_strip_growth_with_length region hregion P hlh hstep hm hpass
  exact ⟨C,hC,hP⟩

end ExtendibilityPaper.Geometry.Circuit

open Lean Elab Command in
run_cmd do
  let required := #[``ExtendibilityPaper.Geometry.Circuit.exists_bounded_strip_growth_with_length,
    ``ExtendibilityPaper.Geometry.Circuit.exists_bounded_strip_growth]
  for decl in required do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
