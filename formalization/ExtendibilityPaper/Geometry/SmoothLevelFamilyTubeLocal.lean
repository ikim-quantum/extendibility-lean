import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local normal coordinates for a regular level in a smooth family

Adding the actual scalar level value makes the parameter-preserving normal
offset a map between equal-dimensional ambient spaces. Its derivative at
zero offset is invertible at every spatially regular point. The inverse
function theorem gives actual local injectivity, without a supplied tube.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevelFamily

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The offset retains both the parameter and the original level value. -/
def augmentedMap (f : P × E → ℝ) (q : (P × E) × ℝ) : (P × E) × ℝ :=
  ((q.1.1, q.1.2 + q.2 • normal f q.1), f q.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem augmentedMap_zero (f : P × E → ℝ) (p : P × E) :
    augmentedMap f (p, 0) = (p, f p) := by simp [augmentedMap]

omit [CompleteSpace E] in
theorem spatialDerivative_eq (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f) (p : P × E) :
    spatialDerivative f p =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ P E) := by
  exact (((hf.differentiable (by simp)) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv

/-- The simplified derivative at zero offset. -/
def augmentedDerivative (f : P × E → ℝ) (p : P × E) :
    ((P × E) × ℝ) →L[ℝ] ((P × E) × ℝ) :=
  let π := ContinuousLinearMap.fst ℝ (P × E) ℝ
  (((ContinuousLinearMap.fst ℝ P E).comp π).prod
    ((ContinuousLinearMap.snd ℝ P E).comp π +
      (ContinuousLinearMap.snd ℝ (P × E) ℝ).smulRight (normal f p))).prod
    ((fderiv ℝ f p).comp π)

@[simp] theorem augmentedDerivative_apply (f : P × E → ℝ) (p : P × E)
    (v : (P × E) × ℝ) :
    augmentedDerivative f p v =
      ((v.1.1, v.1.2 + v.2 • normal f p), fderiv ℝ f p v.1) := rfl

theorem contDiffAt_augmentedMap {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : P × E} (hp : 0 < ‖spatialDerivative f p‖) :
    ContDiffAt ℝ ∞ (augmentedMap f) (p, 0) := by
  exact (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add
    (contDiffAt_snd.smul ((contDiffAt_normal hf hp).comp (p, (0 : ℝ)) contDiffAt_fst)))).prodMk
    (hf.contDiffAt.comp (p, (0 : ℝ)) contDiffAt_fst)

theorem hasFDerivAt_augmentedMap_zero {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : P × E} (hp : 0 < ‖spatialDerivative f p‖) :
    HasFDerivAt (augmentedMap f) (augmentedDerivative f p) (p, 0) := by
  have hπ := hasFDerivAt_fst (𝕜 := ℝ) (p := (p, (0 : ℝ)))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (p, (0 : ℝ)))
  have hn := ((contDiffAt_normal hf hp).differentiableAt (by simp)).hasFDerivAt.comp
    (p, (0 : ℝ)) hπ
  have hh := (hπ.fst.prodMk (hπ.snd.add (hs.smul hn))).prodMk
    (((hf.differentiable (by simp)) p).hasFDerivAt.comp (p, (0 : ℝ)) hπ)
  convert hh using 1 <;> ext v <;> simp [augmentedMap, augmentedDerivative]

theorem augmentedDerivative_injective {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : P × E} (hp : 0 < ‖spatialDerivative f p‖) :
    Function.Injective (augmentedDerivative f p) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change augmentedDerivative f p v = 0 at hv
  have hvp : v.1.1 = 0 := congrArg (fun q => q.1.1) hv
  have hve : v.1.2 + v.2 • normal f p = 0 := congrArg (fun q => q.1.2) hv
  have hvs : fderiv ℝ f p v.1 = 0 := congrArg Prod.snd hv
  have hDz : spatialDerivative f p v.1.2 = 0 := by
    rw [spatialDerivative_eq f hf]
    change fderiv ℝ f p (0, v.1.2) = 0
    rw [← hvp]
    exact hvs
  have hs : v.2 = 0 := by
    have he := congrArg (spatialDerivative f p) hve
    rw [map_add, map_smul, hDz, spatialDerivative_normal f p hp,
      map_zero, zero_add, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hp.ne'
  have he : v.1.2 = 0 := by simpa only [hs, zero_smul, add_zero] using hve
  exact Prod.ext (Prod.ext hvp he) hs

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- Actual local injectivity near the zero section of each regular level. -/
theorem exists_injOn_open_augmentedMap {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : P × E} (hp : 0 < ‖spatialDerivative f p‖) :
    ∃ U, IsOpen U ∧ (p, (0 : ℝ)) ∈ U ∧ InjOn (augmentedMap f) U := by
  let D := augmentedDerivative f p
  have hi : Function.Injective D := augmentedDerivative_injective hf hp
  have hb : Function.Bijective D := ⟨hi,
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt (augmentedMap f) e.toContinuousLinearMap (p, (0 : ℝ)) :=
    hasFDerivAt_augmentedMap_zero hf hp
  have hc := contDiffAt_augmentedMap hf hp
  let q := hc.toOpenPartialHomeomorph (augmentedMap f) hd (by simp)
  exact ⟨q.source, q.open_source, hc.mem_toOpenPartialHomeomorph_source hd (by simp), q.injOn⟩

end ExtendibilityPaper.Geometry.SmoothLevelFamily

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedMap,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedMap_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.spatialDerivative_eq,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative_apply,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_augmentedMap,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.hasFDerivAt_augmentedMap_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative_injective,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_injOn_open_augmentedMap] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
