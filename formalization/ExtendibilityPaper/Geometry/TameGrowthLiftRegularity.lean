import ExtendibilityPaper.Geometry.TameGrowthLocalLift
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Regularity and velocity of continuous projected-boundary lifts

Inside the normal cap, local inverse charts upgrade every continuous lift of
a smooth projected path to a smooth source path. Differentiating the exact
projection equation then identifies the projected tangent velocity. A
unique-differentiability hypothesis on the parameter set is explicit where
needed, so endpoints and isolated parameter sets are not conflated.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

/-- A continuous source lift of a smooth projected path is smooth on every
parameter set while its normal stays in the open unit cap. -/
theorem projectedLift_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set E} {curve : E → N}
    {β : E → normalHyperplane (normal.map y)}
    (hcurve : ContinuousOn curve s) (hβ : ContDiffOn ℝ ∞ β s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = β t) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 (d - 1)) ∞ curve s := by
  intro t ht
  obtain ⟨e,hxe,he,_,_,hinv⟩ :=
    f.exists_projectedBoundary_smoothLocalHomeomorph normal y (curve t) (hcap t ht)
  have hβt : β t ∈ e.target := by
    rw [← hprojected t ht, ← he hxe]
    exact e.map_source hxe
  have hinvAt := hinv.contMDiffAt (e.open_target.mem_nhds hβt)
  have hsmooth := hinvAt.comp_contMDiffWithinAt t (hβ t ht).contMDiffWithinAt
  have hagree : curve =ᶠ[𝓝[s] t] e.symm ∘ β := by
    filter_upwards [(hcurve t ht).eventually (e.open_source.mem_nhds hxe),
      self_mem_nhdsWithin] with u hu hus
    change curve u = e.symm (β u)
    rw [← hprojected u hus, ← he hu]
    exact (e.left_inv hu).symm
  exact hsmooth.congr_of_eventuallyEq_of_mem hagree ht

/-- The derivative of the actual source lift within its parameter set. -/
def projectedLiftDerivative (curve : ℝ → N) (s : Set ℝ) (t : ℝ) :
    ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve s t

/-- The regularity result supplies an actual manifold derivative certificate,
including at endpoints of the parameter set. -/
theorem projectedLift_hasMFDerivWithinAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    {β : ℝ → normalHyperplane (normal.map y)}
    (hcurve : ContinuousOn curve s) (hβ : ContDiffOn ℝ ∞ β s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = β t)
    {t : ℝ} (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve s t
      (projectedLiftDerivative curve s t) :=
  ((f.projectedLift_contMDiffOn normal y hcurve hβ hcap hprojected t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt

/-- Differentiating the exact projection equation gives the ordinary
derivative of the target-space path. -/
theorem projectedLift_hasFDerivWithinAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    {β : ℝ → normalHyperplane (normal.map y)} {t : ℝ} (ht : t ∈ s)
    {D : ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve s t D)
    (hprojected : ∀ u ∈ s, f.projectedBoundary normal y (curve u) = β u) :
    HasFDerivWithinAt β
      ((f.projectedBoundaryDerivative normal y (curve t)).comp D) s t := by
  have hP := ((f.projectedBoundary_contMDiff normal y (curve t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hP.comp_hasMFDerivWithinAt t hD
  exact hcomp.hasFDerivWithinAt.congr' (fun u hu ↦ (hprojected u hu).symm) ht

/-- At a parameter with unique differentiation, the canonical derivatives
satisfy the exact projected derivative identity. -/
theorem projectedLift_derivative_eq (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    {β : ℝ → normalHyperplane (normal.map y)}
    (hcurve : ContinuousOn curve s) (hβ : ContDiffOn ℝ ∞ β s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = β t)
    {t : ℝ} (ht : t ∈ s) (hunique : UniqueDiffWithinAt ℝ s t) :
    (f.projectedBoundaryDerivative normal y (curve t)).comp
        (projectedLiftDerivative curve s t) = fderivWithin ℝ β s t := by
  apply hunique.eq
    (f.projectedLift_hasFDerivWithinAt normal y ht
      (f.projectedLift_hasMFDerivWithinAt normal y hcurve hβ hcap hprojected ht) hprojected)
  exact ((hβ t ht).differentiableWithinAt (by simp)).hasFDerivWithinAt

/-- A continuous lift of an affine projected path is smooth wherever it stays
inside the normal cap. -/
theorem affineProjectedLift_contMDiffOn (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    (base w : normalHyperplane (normal.map y)) (hcurve : ContinuousOn curve s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = base + t • w) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ curve s :=
  f.projectedLift_contMDiffOn normal y hcurve (by fun_prop) hcap hprojected

/-- The projected tangent velocity of an affine lift is exactly `w`.
`UniqueDiffWithinAt` holds at both endpoints of every nondegenerate closed
interval and throughout half-open intervals. -/
theorem affineProjectedLift_velocity (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    (base w : normalHyperplane (normal.map y)) (hcurve : ContinuousOn curve s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = base + t • w)
    {t : ℝ} (ht : t ∈ s) (hunique : UniqueDiffWithinAt ℝ s t) :
    f.projectedBoundaryDerivative normal y (curve t)
      (projectedLiftDerivative curve s t 1) = w := by
  have hD := ((f.affineProjectedLift_contMDiffOn normal y base w hcurve hcap hprojected t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hp := f.projectedLift_hasFDerivWithinAt normal y ht hD hprojected
  have hline : HasDerivAt (fun u : ℝ ↦ base + u • w) w t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const w).const_add base
  have heq := hunique.eq hp hline.hasFDerivAt.hasFDerivWithinAt
  have h := congrArg (fun L : ℝ →L[ℝ] normalHyperplane (normal.map y) ↦ L 1) heq
  change f.projectedBoundaryDerivative normal y (curve t)
    (projectedLiftDerivative curve s t (1 : ℝ)) = (1 : ℝ) • w at h
  simpa only [one_smul] using h

/-- Derivative data in exactly the form needed by the normal-variation
bootstrap, with a proved projected-speed bound. -/
theorem affineProjectedLift_derivative_data (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {s : Set ℝ} {curve : ℝ → N}
    (base w : normalHyperplane (normal.map y)) (hcurve : ContinuousOn curve s)
    (hcap : ∀ t ∈ s, ‖normal.map (curve t) - normal.map y‖ < 1)
    (hprojected : ∀ t ∈ s, f.projectedBoundary normal y (curve t) = base + t • w)
    (hunique : UniqueDiffOn ℝ s) (hw : ‖w‖ ≤ 1) :
    (∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve s t
      (projectedLiftDerivative curve s t)) ∧
    (∀ t ∈ s, ‖f.projectedBoundaryDerivative normal y (curve t)
      (projectedLiftDerivative curve s t 1)‖ ≤ 1) := by
  constructor
  · intro t ht
    exact ((f.affineProjectedLift_contMDiffOn normal y base w hcurve hcap hprojected t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  · intro t ht
    rw [f.affineProjectedLift_velocity normal y base w hcurve hcap hprojected ht (hunique t ht)]
    exact hw

end ExtendibilityPaper.Geometry.ImmersedRegion
