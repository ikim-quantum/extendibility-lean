import ExtendibilityPaper.Geometry.TameGrowthNormalBootstrap
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Ambient endpoint limits for lifted projection paths

The normal-cap bootstrap controls the actual ambient speed of a unit-speed
projected lift by two. The mean value theorem gives a uniform Lipschitz
estimate, including endpoints of closed prefixes. A lift on a half-open
time interval therefore has a Cauchy ambient image and an ambient endpoint
limit. No convergence of the source lift or extension of the lift is assumed.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff NNReal Topology

namespace ExtendibilityPaper.Geometry

section MetricCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative bound on the half-open interval controls both endpoints
of the closed interval; no derivative bound at its final endpoint is needed. -/
theorem curve_lipschitzOnWith_of_hasDerivWithinAt
    {curve velocity : ℝ → E} {a b : ℝ} {K : ℝ≥0}
    (hcurve : ∀ t ∈ Icc a b, HasDerivWithinAt curve (velocity t) (Icc a b) t)
    (hspeed : ∀ t ∈ Ico a b, ‖velocity t‖ ≤ K) :
    LipschitzOnWith K curve (Icc a b) := by
  have hforward (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖curve y - curve x‖ ≤ (K : ℝ) * (y - x) := by
    have hderiv : ∀ t ∈ Icc x y, HasDerivWithinAt curve (velocity t) (Icc x y) t := by
      intro t ht
      exact (hcurve t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).mono
        (Icc_subset_Icc hx.1 hy.2)
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv
      (fun t ht ↦ hspeed t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩)
      y ⟨hxy, le_rfl⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [dist_comm (curve x) (curve y), dist_eq_norm, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hforward x y hx hy hxy
  · simpa only [dist_eq_norm, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hyx)] using hforward y x hy hx hyx

/-- Uniform closed-prefix Lipschitz estimates give the same estimate on the
whole half-open interval. -/
theorem lipschitzOnWith_Ico_of_prefixes
    {F : Type*} [PseudoMetricSpace F] {curve : ℝ → F} {T : ℝ} {K : ℝ≥0}
    (hprefix : ∀ u ∈ Ico 0 T, LipschitzOnWith K curve (Icc 0 u)) :
    LipschitzOnWith K curve (Ico 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hu : max x y ∈ Ico 0 T :=
    ⟨hx.1.trans (le_max_left _ _), max_lt hx.2 hy.2⟩
  exact (hprefix (max x y) hu).dist_le_mul
    x ⟨hx.1, le_max_left _ _⟩ y ⟨hy.1, le_max_right _ _⟩

/-- The image of an approaching-endpoint filter under a Lipschitz path is
Cauchy, even when the endpoint is absent from the path's domain. -/
theorem cauchy_map_nhdsLT_of_lipschitzOnWith
    {F : Type*} [PseudoMetricSpace F] {curve : ℝ → F} {T : ℝ} {K : ℝ≥0}
    (hT : 0 < T) (hcurve : LipschitzOnWith K curve (Ico 0 T)) :
    Cauchy (Filter.map curve (𝓝[<] T)) := by
  have : NeBot (𝓝[Ico 0 T] T) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT]
    infer_instance
  have hc : Cauchy (𝓝[Ico 0 T] T) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hmap := hc.map_of_le hcurve.uniformContinuousOn inf_le_right
  simpa only [nhdsWithin_Ico_eq_nhdsLT hT] using hmap

/-- Completeness gives an actual endpoint limit for every Lipschitz path
on a finite half-open time interval. -/
theorem exists_endpoint_of_lipschitzOnWith
    {F : Type*} [PseudoMetricSpace F] [CompleteSpace F]
    {curve : ℝ → F} {T : ℝ} {K : ℝ≥0}
    (hT : 0 < T) (hcurve : LipschitzOnWith K curve (Ico 0 T)) :
    ∃ endpoint : F, Tendsto curve (𝓝[<] T) (𝓝 endpoint) :=
  cauchy_map_iff_exists_tendsto.mp (cauchy_map_nhdsLT_of_lipschitzOnWith hT hcurve)

end MetricCurves

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- The bootstrap and the projection estimate bound the actual ambient
speed by two throughout a lifted unit-speed projected path. -/
theorem CurvatureBound.projectedPath_ambientSpeed
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (hT : T ≤ R / 8)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hprojected : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t) (curveDerivative t 1)‖ ≤ 1) :
    ∀ t ∈ Ico 0 T, ‖f.boundaryDerivative (curve t) (curveDerivative t 1)‖ ≤ 2 := by
  intro t ht
  have hcap := hcurvature.projectedPath_normalVariation hR hT hcurve hprojected
    t (Ico_subset_Icc_self ht)
  have hfactor := f.boundaryDerivative_norm_le_two_mul_projected normal
    (curve 0) (curve t) (by linarith : ‖normal.map (curve t) - normal.map (curve 0)‖ ≤ 1 / 2)
    (curveDerivative t 1)
  linarith [hprojected t ht]

/-- A short projected lift is uniformly 2-Lipschitz in the actual ambient
position, without a separate normal-cap assumption. -/
theorem CurvatureBound.projectedPath_ambientLipschitz
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (hT : T ≤ R / 8)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hprojected : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t) (curveDerivative t 1)‖ ≤ 1) :
    LipschitzOnWith 2 (fun t ↦ f.boundaryMap (curve t)) (Icc 0 T) :=
  curve_lipschitzOnWith_of_hasDerivWithinAt
    (fun t ht ↦ f.boundaryCurve_hasDerivWithinAt (hcurve t ht))
    (hcurvature.projectedPath_ambientSpeed hR hT hcurve hprojected)

/-- Every smooth closed prefix has the same Lipschitz bound, so a short
half-open projected lift has a uniform ambient Lipschitz bound. -/
theorem CurvatureBound.projectedPath_ambientLipschitz_Ico
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (hT : T ≤ R / 8)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ u ∈ Ico 0 T, ∀ t ∈ Icc 0 u,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 u) t (curveDerivative t))
    (hprojected : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t) (curveDerivative t 1)‖ ≤ 1) :
    LipschitzOnWith 2 (fun t ↦ f.boundaryMap (curve t)) (Ico 0 T) := by
  apply lipschitzOnWith_Ico_of_prefixes
  intro u hu
  exact hcurvature.projectedPath_ambientLipschitz hR (hu.2.le.trans hT)
    (hcurve u hu) (fun t ht ↦ hprojected t ⟨ht.1, ht.2.trans hu.2⟩)

/-- A short half-open unit-speed projected lift has an ambient endpoint
limit. Compact-source continuation can use this limit without assuming
that the source curve has already converged. -/
theorem CurvatureBound.projectedPath_exists_ambientEndpoint
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (hTpos : 0 < T) (hT : T ≤ R / 8)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ u ∈ Ico 0 T, ∀ t ∈ Icc 0 u,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 u) t (curveDerivative t))
    (hprojected : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t) (curveDerivative t 1)‖ ≤ 1) :
    ∃ endpoint : Ambient d,
      Tendsto (fun t ↦ f.boundaryMap (curve t)) (𝓝[<] T) (𝓝 endpoint) :=
  exists_endpoint_of_lipschitzOnWith hTpos
    (hcurvature.projectedPath_ambientLipschitz_Ico hR hT hcurve hprojected)

end ImmersedRegion

end ExtendibilityPaper.Geometry
