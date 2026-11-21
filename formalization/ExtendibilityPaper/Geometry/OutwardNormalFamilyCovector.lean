import ExtendibilityPaper.Geometry.OutwardNormalFamily

/-! # Inverse-dual normal formula for product collar coordinates
The source needs only a Banach norm, so the formula applies to the literal
product tangent coordinates of an inward collar without changing their norm.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry.OutwardNormalFamily
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def dualConormal (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (ℓ.comp A.symm.toContinuousLinearMap)

theorem dualConormal_inner (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ) (v : V) :
    inner ℝ (dualConormal A ℓ) (A v) = ℓ v := by
  rw [dualConormal, InnerProductSpace.toDual_symm_apply]
  simp

theorem dualConormal_ne_zero (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ) {v₀ : V}
    (hℓ : ℓ v₀ = 1) : dualConormal A ℓ ≠ 0 := by
  intro hz
  have h := dualConormal_inner A ℓ v₀
  rw [hz, inner_zero_left, hℓ] at h
  norm_num at h

theorem normal_eq_dualFormula (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ) {v₀ : V}
    (hℓ : ℓ v₀ = 1) {n : E} (hn : ‖n‖ = 1)
    (horth : ∀ v, ℓ v = 0 → inner ℝ (A v) n = 0)
    (hinward : inner ℝ (A v₀) n ≤ 0) :
    n = -(‖dualConormal A ℓ‖⁻¹ • dualConormal A ℓ) := by
  let c := inner ℝ (A v₀) n
  have hc : n = c • dualConormal A ℓ := by
    apply ext_inner_left ℝ
    intro y
    let v := A.symm y
    have ht : ℓ (v - ℓ v • v₀) = 0 := by simp [hℓ]
    have he := horth (v - ℓ v • v₀) ht
    simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left] at he
    rw [real_inner_smul_right, real_inner_comm (dualConormal A ℓ) y,
      dualConormal, InnerProductSpace.toDual_symm_apply]
    change inner ℝ y n = c * ℓ v
    have hAv : A v = y := A.apply_symm_apply y
    rw [hAv] at he
    dsimp only [c]
    nlinarith
  have hn' : (-c) * ‖dualConormal A ℓ‖ = 1 := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonpos hinward] at hn
    exact hn
  have hnorm : ‖dualConormal A ℓ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (dualConormal_ne_zero A ℓ hℓ)
  have hscalar : c = -‖dualConormal A ℓ‖⁻¹ := by
    have hh := (eq_div_iff hnorm).mpr hn'
    simpa using congrArg Neg.neg hh
  rw [hc, hscalar, neg_smul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiffAt_dualConormal {m : WithTop ℕ∞} (A : P → V ≃L[ℝ] E)
    (ℓ : V →L[ℝ] ℝ) {p : P}
    (hA : ContDiffAt ℝ m (fun q => (A q).toContinuousLinearMap) p) :
    ContDiffAt ℝ m (fun q => dualConormal (A q) ℓ) p := by
  have hi := (contDiffAt_map_inverse (A p)).comp p hA
  have hc := (contDiffAt_const (c := ℓ)).clm_comp hi
  have hh := (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp p hc
  simpa [dualConormal, ContinuousLinearMap.inverse, Function.comp_def] using hh

theorem contDiffAt_normal_of_covector {m : WithTop ℕ∞} (A : P → V ≃L[ℝ] E)
    (ℓ : V →L[ℝ] ℝ) {v₀ : V} (hℓ : ℓ v₀ = 1) {p : P}
    (hA : ContDiffAt ℝ m (fun q => (A q).toContinuousLinearMap) p) (n : P → E)
    (hgeom : ∀ᶠ q in nhds p, ‖n q‖ = 1 ∧
      (∀ v, ℓ v = 0 → inner ℝ (A q v) (n q) = 0) ∧
      inner ℝ (A q v₀) (n q) ≤ 0) : ContDiffAt ℝ m n p := by
  have hc := contDiffAt_dualConormal A ℓ hA
  have hh := (((hc.norm ℝ (dualConormal_ne_zero (A p) ℓ hℓ)).inv
    (norm_ne_zero_iff.mpr (dualConormal_ne_zero (A p) ℓ hℓ))).smul hc).neg
  apply hh.congr_of_eventuallyEq
  filter_upwards [hgeom] with q hq
  exact normal_eq_dualFormula (A q) ℓ hℓ hq.1 hq.2.1 hq.2.2

/-- Unbundled operator formula, defined everywhere for use in local regularity proofs. -/
def operatorNormal (ℓ : V →L[ℝ] ℝ) (L : V →L[ℝ] E) : E :=
  let z := (InnerProductSpace.toDual ℝ E).symm (ℓ.comp L.inverse);
  -(‖z‖⁻¹ • z)

@[simp] theorem operatorNormal_equiv (ℓ : V →L[ℝ] ℝ) (A : V ≃L[ℝ] E) :
    operatorNormal ℓ A.toContinuousLinearMap = -(‖dualConormal A ℓ‖⁻¹ • dualConormal A ℓ) := by
  simp [operatorNormal, dualConormal, ContinuousLinearMap.inverse]

theorem contDiffAt_operatorNormal {m : WithTop ℕ∞} (A : V ≃L[ℝ] E)
    (ℓ : V →L[ℝ] ℝ) {v₀ : V} (hℓ : ℓ v₀ = 1) :
    ContDiffAt ℝ m (operatorNormal ℓ) A.toContinuousLinearMap := by
  have hi := contDiffAt_map_inverse (n := m) A
  have hc := (contDiffAt_const (c := ℓ)).clm_comp hi
  have hz := (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp A.toContinuousLinearMap hc
  have hne : (InnerProductSpace.toDual ℝ E).symm (ℓ.comp A.toContinuousLinearMap.inverse) ≠ 0 := by
    simpa [dualConormal, ContinuousLinearMap.inverse] using dualConormal_ne_zero A ℓ hℓ
  exact (((hz.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hz).neg

end ExtendibilityPaper.Geometry.OutwardNormalFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.OutwardNormalFamily.dualConormal_ne_zero,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.normal_eq_dualFormula,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.contDiffAt_normal_of_covector] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
