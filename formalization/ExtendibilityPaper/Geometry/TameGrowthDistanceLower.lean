import ExtendibilityPaper.Geometry.TameGrowthSourceMetric
import ExtendibilityPaper.Geometry.TameGrowthNormalVariation
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame

/-!
# Ambient distance is bounded by source boundary distance

The pullback metric measures precisely the ambient speed of source curves.
Consequently ambient endpoint distance, and every orthogonal projection of
it, are bounded by intrinsic boundary distance.  Distinct immersed source
occurrences are retained, and no connectedness assumption is needed.
-/

noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

/-- Every continuously differentiable source curve has ambient endpoint
distance at most its length in the immersion's pullback metric. -/
theorem ambient_edist_le_boundary_pathELength (f : ImmersedRegion d M N)
    {curve : ℝ → N} {a b : ℝ}
    (hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) 1 curve (Icc a b)) (hab : a < b) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
      f.boundaryRiemannianBundle
    edist (f.boundaryMap (curve a)) (f.boundaryMap (curve b)) ≤
      Manifold.pathELength (𝓡 (d - 1)) curve a b := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  have hcomp : ContDiffOn ℝ 1 (f.boundaryMap ∘ curve) (Icc a b) :=
    ((f.boundaryMap.contMDiff.of_le (by simp)).comp_contMDiffOn hcurve).contDiffOn
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  rw [edist_comm, edist_eq_enorm_sub]
  apply (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hcomp hab.le).trans_eq
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  have hD := ((hcurve t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hder := f.boundaryCurve_hasDerivWithinAt hD
  change ‖derivWithin (fun u => f.boundaryMap (curve u)) (Icc a b) t‖ₑ = _
  rw [hder.derivWithin (uniqueDiffOn_Icc hab t ht)]
  simp only [← ofReal_norm]
  congr 1
  exact (f.boundary_tangent_norm _ _).symm

/-- The immersed boundary map is distance nonincreasing from the actual
source Riemannian metric to ambient Euclidean space. -/
theorem ambient_edist_le_boundaryEDist [T3Space N] (f : ImmersedRegion d M N) (x y : N) :
    edist (f.boundaryMap x) (f.boundaryMap y) ≤ f.boundaryEDist x y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  change edist (f.boundaryMap x) (f.boundaryMap y) ≤
    Manifold.riemannianEDist (𝓡 (d - 1)) x y
  simp only [Manifold.riemannianEDist, le_iInf_iff]
  intro γ hγ
  let curve : ℝ → N := γ ∘ projIcc 0 1 zero_le_one
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) 1 curve (Icc 0 1) :=
    hγ.comp_contMDiffOn contMDiffOn_projIcc
  rw [Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  simpa [curve]
    using f.ambient_edist_le_boundary_pathELength hcurve zero_lt_one

/-- The fixed tangent-hyperplane projection is also distance nonincreasing
from the boundary's intrinsic metric. -/
theorem projectedBoundary_edist_le_boundaryEDist [T3Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (center x y : N) :
    edist (f.projectedBoundary normal center x) (f.projectedBoundary normal center y) ≤
      f.boundaryEDist x y := by
  apply le_trans _ (f.ambient_edist_le_boundaryEDist x y)
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  simp only [dist_eq_norm, projectedBoundary, Function.comp_apply, ← map_sub]
  exact projectionToHyperplane_norm_le (normal.map center) (normal.norm_one center) _

/-- Ambient displacement in the usual real norm, embedded in the extended
nonnegative reals to allow different connected components. -/
theorem ambient_norm_sub_le_boundaryEDist [T3Space N]
    (f : ImmersedRegion d M N) (x y : N) :
    ENNReal.ofReal ‖f.boundaryMap x - f.boundaryMap y‖ ≤ f.boundaryEDist x y := by
  simpa only [edist_dist, dist_eq_norm] using f.ambient_edist_le_boundaryEDist x y

/-- The projected displacement is bounded by source distance, in norm form. -/
theorem projectedBoundary_norm_sub_le_boundaryEDist [T3Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (center x y : N) :
    ENNReal.ofReal ‖f.projectedBoundary normal center x - f.projectedBoundary normal center y‖ ≤
      f.boundaryEDist x y := by
  simpa only [edist_dist, dist_eq_norm] using
    f.projectedBoundary_edist_le_boundaryEDist normal center x y

/-- The ambient immersion is one-Lipschitz for the constructed source metric. -/
theorem boundaryMap_lipschitzWith [T3Space N] (f : ImmersedRegion d M N) :
    letI := f.boundaryEMetricSpace
    LipschitzWith 1 (f.boundaryMap : N → Ambient d) := by
  let := f.boundaryEMetricSpace
  intro x y
  simpa only [boundaryEDist, ENNReal.coe_one, one_mul] using f.ambient_edist_le_boundaryEDist x y

/-- The projected boundary map is one-Lipschitz for the constructed source metric. -/
theorem projectedBoundary_lipschitzWith [T3Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (center : N) :
    letI := f.boundaryEMetricSpace
    LipschitzWith 1 (f.projectedBoundary normal center) := by
  let := f.boundaryEMetricSpace
  intro x y
  simpa only [boundaryEDist, ENNReal.coe_one, one_mul] using
    f.projectedBoundary_edist_le_boundaryEDist normal center x y

end ImmersedRegion
end ExtendibilityPaper.Geometry
