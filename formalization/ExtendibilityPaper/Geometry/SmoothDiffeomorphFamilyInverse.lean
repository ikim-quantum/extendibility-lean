import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Joint smoothness of inverse diffeomorphisms

The total map `(s,x) ↦ (s,H s x)` is bijective and has invertible block
derivative. The inverse function theorem therefore gives joint smoothness
of its inverse, including smooth dependence on the parameter. No continuity
or differentiability of the inverse family is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A diffeomorphism has an invertible actual derivative. -/
theorem diffeomorph_fderiv_bijective (h : E ≃ₘ[ℝ] E) (x : E) :
    Function.Bijective (fderiv ℝ h x) := by
  have hcomp := ((h.symm.contDiff.differentiable (by simp)) (h x)).hasFDerivAt.comp x
    ((h.contDiff.differentiable (by simp)) x).hasFDerivAt
  have hleft : (fderiv ℝ h.symm (h x)).comp (fderiv ℝ h x) =
      ContinuousLinearMap.id ℝ E := by
    apply hcomp.unique
    have hid : (⇑h.symm ∘ ⇑h) = id := funext h.symm_apply_apply
    rw [hid]
    exact hasFDerivAt_id (𝕜 := ℝ) x
  have hi : Function.Injective (fderiv ℝ h x) := by
    intro v w hvw
    have hv := congrArg (fun D : E →L[ℝ] E => D v) hleft
    have hw := congrArg (fun D : E →L[ℝ] E => D w) hleft
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    exact hv.symm.trans ((congrArg (fderiv ℝ h.symm (h x)) hvw).trans hw)
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ h x).toLinearMap)).mp hi⟩

/-- The total equivalence keeps the parameter unchanged. -/
def totalEquiv (H : P → E ≃ₘ[ℝ] E) : (P × E) ≃ (P × E) where
  toFun sx := (sx.1, H sx.1 sx.2)
  invFun sy := (sy.1, (H sy.1).symm sy.2)
  left_inv sx := Prod.ext rfl ((H sx.1).symm_apply_apply sx.2)
  right_inv sy := Prod.ext rfl ((H sy.1).apply_symm_apply sy.2)

variable (H : P → E ≃ₘ[ℝ] E)
  (hH : ContDiff ℝ ∞ (fun sx : P × E => H sx.1 sx.2))

include hH in
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem contDiff_totalEquiv : ContDiff ℝ ∞ (totalEquiv H) :=
  contDiff_fst.prodMk hH

include hH in
/-- The block derivative is invertible because the parameter block is the
identity and the fiber block is the derivative of an actual diffeomorphism. -/
theorem totalEquiv_fderiv_bijective (sx : P × E) :
    Function.Bijective (fderiv ℝ (totalEquiv H) sx) := by
  let D := fderiv ℝ (totalEquiv H) sx
  have hD : HasFDerivAt (totalEquiv H) D sx :=
    ((contDiff_totalEquiv H hH).differentiable (by simp) sx).hasFDerivAt
  have hfst : (ContinuousLinearMap.fst ℝ P E).comp D = ContinuousLinearMap.fst ℝ P E :=
    hD.fst.unique hasFDerivAt_fst
  have hfiber : HasFDerivAt (H sx.1)
      (((ContinuousLinearMap.snd ℝ P E).comp D).comp (ContinuousLinearMap.inr ℝ P E)) sx.2 := by
    simpa only [Function.comp_def, totalEquiv, Equiv.coe_fn_mk] using
      hD.snd.comp sx.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) sx.1 sx.2)
  have he : ((ContinuousLinearMap.snd ℝ P E).comp D).comp (ContinuousLinearMap.inr ℝ P E) =
      fderiv ℝ (H sx.1) sx.2 := hfiber.fderiv.symm
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D v = 0 at hv
    have hv1 : v.1 = 0 := by
      have hh := congrArg (fun A : (P × E) →L[ℝ] P => A v) hfst
      simpa [hv] using hh.symm
    have hv2 : v.2 = 0 := by
      apply (diffeomorph_fderiv_bijective (H sx.1) sx.2).injective
      rw [map_zero, ← he]
      have hh := congrArg Prod.snd hv
      simpa [← hv1] using hh
    exact Prod.ext hv1 hv2
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

private def derivativeEquiv (sx : P × E) : (P × E) ≃L[ℝ] (P × E) :=
  (LinearEquiv.ofBijective (fderiv ℝ (totalEquiv H) sx).toLinearMap
    (totalEquiv_fderiv_bijective H hH sx)).toContinuousLinearEquivOfContinuous
      (fderiv ℝ (totalEquiv H) sx).continuous

private def totalHomeomorph : (P × E) ≃ₜ (P × E) :=
  (totalEquiv H).toHomeomorphOfContinuousOpen (contDiff_totalEquiv H hH).continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (f' := derivativeEquiv H hH)
      (fun sx => (contDiff_totalEquiv H hH).contDiffAt.hasStrictFDerivAt'
        ((contDiff_totalEquiv H hH).differentiable (by simp) sx).hasFDerivAt (by simp)))

private theorem contDiff_totalHomeomorph_symm :
    ContDiff ℝ ∞ (totalHomeomorph H hH).symm := by
  rw [contDiff_iff_contDiffAt]
  intro sy
  let e := totalHomeomorph H hH
  let D := derivativeEquiv H hH (e.symm sy)
  apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (by trivial)
  · exact ((contDiff_totalEquiv H hH).differentiable (by simp) (e.symm sy)).hasFDerivAt
  · exact (contDiff_totalEquiv H hH).contDiffAt

include hH in
/-- A jointly smooth family of actual diffeomorphisms has jointly smooth
inverse, with no inverse-family regularity hypothesis. -/
theorem contDiff_inverse_family :
    ContDiff ℝ ∞ (fun sy : P × E => (H sy.1).symm sy.2) :=
  (contDiff_totalHomeomorph_symm H hH).snd

/-- The total parameter-preserving map is itself an actual diffeomorphism. -/
def totalDiffeomorph : (P × E) ≃ₘ[ℝ] (P × E) where
  toEquiv := totalEquiv H
  contMDiff_toFun := (contDiff_totalEquiv H hH).contMDiff
  contMDiff_invFun := (contDiff_totalHomeomorph_symm H hH).contMDiff

@[simp] theorem totalDiffeomorph_apply (sx : P × E) :
    totalDiffeomorph H hH sx = (sx.1, H sx.1 sx.2) := rfl

@[simp] theorem totalDiffeomorph_symm_apply (sy : P × E) :
    (totalDiffeomorph H hH).symm sy = (sy.1, (H sy.1).symm sy.2) := rfl

end ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.totalEquiv,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.contDiff_totalEquiv,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.totalEquiv_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.totalDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.totalDiffeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.totalDiffeomorph_symm_apply] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
