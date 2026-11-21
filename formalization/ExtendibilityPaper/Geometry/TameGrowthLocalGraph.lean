import ExtendibilityPaper.Geometry.TameGrowthProjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Initial local graph coordinates for the immersed boundary

The normal hyperplane has the same dimension as the boundary. The injective
projected derivative is therefore an isomorphism. The inverse function theorem
then gives actual open inverse neighborhoods in a preferred source chart.
This is a local construction, without an asserted uniform chart radius.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry

/-- The orthogonal complement of a unit vector in Euclidean `d`-space has
dimension `d-1`. -/
theorem finrank_normalHyperplane {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    Module.finrank ℝ (normalHyperplane n) = d - 1 := by
  have hne : n ≠ 0 := by intro h; simp [h] at hn
  have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ ((ℝ ∙ n)ᗮ) = d - 1
  omega

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- Domain and codomain of the projected derivative have equal dimensions. -/
theorem projectedBoundary_dimension_eq (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) :
    Module.finrank ℝ (TangentSpace (𝓡 (d - 1)) x) =
      Module.finrank ℝ (normalHyperplane (normal.map y)) := by
  calc
    _ = d - 1 := by
      simpa only [finrank_euclideanSpace_fin] using
        (tangentSpaceCastModel (𝓡 (d - 1)) x).toLinearEquiv.finrank_eq
    _ = _ := (finrank_normalHyperplane (normal.map y) (normal.norm_one y)).symm

/-- The actual projected derivative is bijective on the normal cap. -/
theorem projectedBoundaryDerivative_bijective (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    Function.Bijective (f.projectedBoundaryDerivative normal y x) := by
  have hi := f.projectedBoundary_differential_injective normal y x hclose
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f.projectedBoundary_dimension_eq normal y x)).mp hi⟩

/-- The derivative isomorphism used for the inverse function theorem. -/
def projectedBoundaryDerivativeEquiv (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    TangentSpace (𝓡 (d - 1)) x ≃L[ℝ] normalHyperplane (normal.map y) :=
  (LinearEquiv.ofBijective (f.projectedBoundaryDerivative normal y x).toLinearMap
    (f.projectedBoundaryDerivative_bijective normal y x hclose)).toContinuousLinearEquiv

@[simp]
theorem projectedBoundaryDerivativeEquiv_apply (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    f.projectedBoundaryDerivativeEquiv normal y x hclose v =
      f.projectedBoundaryDerivative normal y x v := rfl

/-- The boundary projection is smooth as a map into the fixed hyperplane. -/
theorem projectedBoundary_contMDiff (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) :
    ContMDiff (𝓡 (d - 1)) (modelWithCornersSelf ℝ (normalHyperplane (normal.map y))) ∞
      (f.projectedBoundary normal y) :=
  (projectionToHyperplane (normal.map y) (normal.norm_one y)).contMDiff.comp f.boundaryMap.contMDiff

/-- The projected boundary in the preferred chart at `x`. -/
def projectedBoundaryInChart (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) : Ambient (d - 1) → normalHyperplane (normal.map y) :=
  writtenInExtChartAt (𝓡 (d - 1))
    (modelWithCornersSelf ℝ (normalHyperplane (normal.map y))) x (f.projectedBoundary normal y)

/-- The chart-written projection is smooth at the chart center. -/
theorem projectedBoundaryInChart_contDiffAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) :
    ContDiffAt ℝ ∞ (f.projectedBoundaryInChart normal y x) (extChartAt (𝓡 (d - 1)) x x) := by
  have h := (contMDiffAt_iff.mp (f.projectedBoundary_contMDiff normal y x)).2
  simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
    projectedBoundaryInChart, writtenInExtChartAt] using h

/-- The ordinary derivative of the chart-written projection is injective. -/
theorem projectedBoundaryInChart_fderiv_injective (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    Function.Injective (fderiv ℝ (f.projectedBoundaryInChart normal y x)
      (extChartAt (𝓡 (d - 1)) x x)) := by
  have hd := (f.projectedBoundary_contMDiff normal y x).mdifferentiableAt (by simp)
  intro v w hvw
  apply (tangentSpaceCastModel (𝓡 (d - 1)) x).symm.injective
  apply f.projectedBoundary_differential_injective normal y x hclose
  rw [hd.mfderiv]
  simpa only [projectedBoundaryInChart, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (tangentSpaceCastModel
      (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
      (f.projectedBoundary normal y x)).symm hvw

/-- Actual open inverse neighborhoods for the projected boundary in preferred
coordinates, with a smooth inverse at the base point. No uniform radius is
asserted by this local inverse theorem. -/
theorem exists_projectedBoundaryInChart_localInverse (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    ∃ e : OpenPartialHomeomorph (Ambient (d - 1)) (normalHyperplane (normal.map y)),
      (e : Ambient (d - 1) → normalHyperplane (normal.map y)) =
        f.projectedBoundaryInChart normal y x ∧
      extChartAt (𝓡 (d - 1)) x x ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm
        (f.projectedBoundaryInChart normal y x (extChartAt (𝓡 (d - 1)) x x)) := by
  let g := f.projectedBoundaryInChart normal y x
  let z := extChartAt (𝓡 (d - 1)) x x
  let A := fderiv ℝ g z
  have hA : Function.Injective A := f.projectedBoundaryInChart_fderiv_injective normal y x hclose
  have hdim : Module.finrank ℝ (Ambient (d - 1)) =
      Module.finrank ℝ (normalHyperplane (normal.map y)) := by
    rw [finrank_euclideanSpace_fin, finrank_normalHyperplane _ (normal.norm_one y)]
  let L := (A.toLinearMap.linearEquivOfInjective hA hdim).toContinuousLinearEquiv
  have hg : ContDiffAt ℝ ∞ g z := f.projectedBoundaryInChart_contDiffAt normal y x
  have hg' : HasFDerivAt g L.toContinuousLinearMap z := by
    convert (hg.differentiableAt (by simp)).hasFDerivAt using 1
    ext v
    rfl
  refine ⟨hg.toOpenPartialHomeomorph g hg' (by simp), rfl,
    hg.mem_toOpenPartialHomeomorph_source hg' (by simp), ?_⟩
  exact hg.to_localInverse hg' (by simp)

/-- In its preferred chart the coordinate formula recovers the actual
projected boundary map on the chart source. -/
theorem projectedBoundaryInChart_chartAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x z : N)
    (hz : z ∈ (chartAt (Ambient (d - 1)) x).source) :
    f.projectedBoundaryInChart normal y x (chartAt (Ambient (d - 1)) x z) =
      f.projectedBoundary normal y z := by
  change f.projectedBoundary normal y
    ((chartAt (Ambient (d - 1)) x).symm (chartAt (Ambient (d - 1)) x z)) = _
  rw [(chartAt (Ambient (d - 1)) x).left_inv hz]

/-- The coordinate inverse pulls back to an actual local homeomorphism from
an open neighborhood in the boundary source to an open part of the fixed
hyperplane. The inverse equations concern the actual projected boundary. -/
theorem exists_projectedBoundary_localHomeomorph (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    ∃ e : OpenPartialHomeomorph N (normalHyperplane (normal.map y)),
      x ∈ e.source ∧ Set.EqOn e (f.projectedBoundary normal y) e.source ∧
      (∀ z ∈ e.source, e.symm (f.projectedBoundary normal y z) = z) ∧
      (∀ v ∈ e.target, f.projectedBoundary normal y (e.symm v) = v) := by
  obtain ⟨L, hL, hx, _⟩ := f.exists_projectedBoundaryInChart_localInverse normal y x hclose
  let e := (chartAt (Ambient (d - 1)) x).trans L
  have hx' : x ∈ e.source := ⟨mem_chart_source _ _, hx⟩
  have he : Set.EqOn e (f.projectedBoundary normal y) e.source := by
    intro z hz
    change L (chartAt (Ambient (d - 1)) x z) = _
    rw [hL]
    exact f.projectedBoundaryInChart_chartAt normal y x z hz.1
  refine ⟨e, hx', he, ?_, ?_⟩
  · intro z hz
    rw [← he hz]
    exact e.left_inv hz
  · intro v hv
    rw [← he (e.map_target hv)]
    exact e.right_inv hv

end ImmersedRegion
end ExtendibilityPaper.Geometry
