import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Nearest-point orthogonality for the actual immersed boundary

A local minimum of squared distance has normal displacement. This is a
local differential statement, with no compactness, curvature, or normal-tube
injectivity assumption. Global nearest points are a direct special case.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

omit [NeZero d] in
private theorem localMin_mfderiv_eq_zero {F : N → ℝ} {x : N}
    (hF : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, ℝ) F x)
    (hmin : IsLocalMin F x) :
    mfderiv (𝓡 (d - 1)) 𝓘(ℝ, ℝ) F x = 0 := by
  have hm : IsLocalMin (F ∘ (extChartAt (𝓡 (d - 1)) x).symm)
      (extChartAt (𝓡 (d - 1)) x x) := by
    apply IsLocalMin.comp_continuous _ (continuousAt_extChartAt_symm x)
    simpa only [extChartAt_to_inv] using hmin
  have hw : writtenInExtChartAt (𝓡 (d - 1)) 𝓘(ℝ, ℝ) x F =
      F ∘ (extChartAt (𝓡 (d - 1)) x).symm := rfl
  rw [hF.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hw,
    hm.fderiv_eq_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- At a local distance minimum, the displacement is orthogonal to every
actual boundary tangent vector. -/
theorem nearest_displacement_orthogonal (f : ImmersedRegion d M N)
    (z : Ambient d) (x : N)
    (hmin : IsLocalMin (fun y => ‖z - f.boundaryMap y‖ ^ 2) x)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    inner ℝ (z - f.boundaryMap x) (f.boundaryDerivative x v) = 0 := by
  have hf := (f.boundaryMap.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hd := (hasMFDerivAt_const z x).sub hf
  have hs := (hasStrictFDerivAt_norm_sq (z - f.boundaryMap x)).hasFDerivAt.hasMFDerivAt.comp x hd
  change HasMFDerivAt (𝓡 (d - 1)) 𝓘(ℝ, ℝ)
    (fun y => ‖z - f.boundaryMap y‖ ^ 2) x
    ((2 • innerSL ℝ (z - f.boundaryMap x)).comp (0 - f.boundaryDerivative x)) at hs
  have he := localMin_mfderiv_eq_zero hs.mdifferentiableAt hmin
  rw [hs.mfderiv] at he
  have hv := congrArg (fun D : TangentSpace (𝓡 (d - 1)) x →L[ℝ] ℝ => D v) he
  simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
    two_smul, add_apply, innerSL_apply_apply, inner_neg_right, zero_apply] at hv
  linarith

/-- A local squared-distance minimizer lies on the actual normal line,
and the normal parameter has its actual Euclidean length. -/
theorem normal_direction_of_isLocalMin_norm_sq (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (z : Ambient d) (x : N)
    (hmin : IsLocalMin (fun y => ‖z - f.boundaryMap y‖ ^ 2) x) :
    ∃ t : ℝ, z = f.boundaryMap x + t • normal.map x ∧
      |t| = dist z (f.boundaryMap x) := by
  have ho : z - f.boundaryMap x ∈ (normalHyperplane (normal.map x))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨v, hv⟩ := (f.projectedBoundaryDerivative_bijective normal x x (by simp)).surjective
      (⟨w, hw⟩ : normalHyperplane (normal.map x))
    have hv' : f.boundaryDerivative x v = w := by
      have he := congrArg Subtype.val hv
      rw [projectedBoundaryDerivative, projectedBoundary_mfderiv] at he
      change horizontalProjection (normal.map x) (f.boundaryDerivative x v) = w at he
      have horth : inner ℝ (normal.map x) (f.boundaryDerivative x v) = 0 := by
        rw [real_inner_comm]
        exact normal.orthogonal x v
      simpa only [horizontalProjection_apply, horth, zero_smul, sub_zero] using he
    rw [← hv', real_inner_comm]
    exact f.nearest_displacement_orthogonal z x hmin v
  have hspan : z - f.boundaryMap x ∈ ℝ ∙ normal.map x := by
    simpa only [normalHyperplane, Submodule.orthogonal_orthogonal] using ho
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
  refine ⟨t, ?_, ?_⟩
  · exact (sub_eq_iff_eq_add.mp ht.symm).trans (add_comm _ _)
  · rw [dist_eq_norm, ← ht, norm_smul, normal.norm_one, mul_one, Real.norm_eq_abs]

/-- The unsquared distance formulation used for constrained nearest points
that lie in the relative interior of a boundary patch. -/
theorem normal_direction_of_isLocalMin_dist (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (z : Ambient d) (x : N)
    (hmin : IsLocalMin (fun y => dist z (f.boundaryMap y)) x) :
    ∃ t : ℝ, z = f.boundaryMap x + t • normal.map x ∧
      |t| = dist z (f.boundaryMap x) := by
  apply f.normal_direction_of_isLocalMin_norm_sq normal z x
  filter_upwards [hmin] with y hy
  simpa only [dist_eq_norm] using (sq_le_sq₀ (dist_nonneg) (dist_nonneg)).2 hy

/-- A global boundary-distance minimizer is an actual normal-tube point.
Existence of such a minimizer is deliberately separate. -/
theorem normal_direction_of_distance_minimizer (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (z : Ambient d) (x : N)
    (hmin : ∀ y, dist z (f.boundaryMap x) ≤ dist z (f.boundaryMap y)) :
    ∃ t : ℝ, z = f.boundaryMap x + t • normal.map x ∧
      |t| = dist z (f.boundaryMap x) :=
  f.normal_direction_of_isLocalMin_dist normal z x (Eventually.of_forall hmin)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.nearest_displacement_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normal_direction_of_isLocalMin_norm_sq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normal_direction_of_isLocalMin_dist,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normal_direction_of_distance_minimizer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
