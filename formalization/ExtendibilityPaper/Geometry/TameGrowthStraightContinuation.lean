import ExtendibilityPaper.Geometry.TameGrowthCapMap
import ExtendibilityPaper.Geometry.TameGrowthCapContinuation
import ExtendibilityPaper.Geometry.TameGrowthLiftRegularity
import ExtendibilityPaper.Geometry.TameGrowthPathLimit

/-!
# Endpoint continuation for short straight projected lifts

A continuous lift in the open normal cap acquires its actual derivative
from the smooth local inverse. Curvature then bounds its normal variation
and ambient speed. The ambient limit and compactness of the source produce
a source endpoint still in the quarter cap, hence in the original open cap.
This proves the endpoint criterion needed by local-homeomorphism path lifting.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]

/-- Every short straight lift starting at the cap's base point has a source
endpoint in that same cap, at the prescribed terminal projected position.
No source derivative, normal-cap improvement, or endpoint is assumed. -/
theorem CurvatureBound.straightCapPath_exists_endpoint
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (hTpos : 0 < T) (hT : T ≤ R / 8) (y : N)
    (w : normalHyperplane (normal.map y)) (hw : ‖w‖ ≤ 1)
    {γ : ℝ → normalCap normal y}
    (hγ : ContinuousOn γ (Ico 0 T)) (hγzero : γ 0 = normalCapBasepoint normal y)
    (hprojected : ∀ t ∈ Ico 0 T,
      f.capProjection normal y (γ t) = f.projectedBoundary normal y y + t • w) :
    ∃ x : normalCap normal y, Tendsto γ (𝓝[<] T) (𝓝 x) ∧
      f.capProjection normal y x = f.projectedBoundary normal y y + T • w := by
  let curve : ℝ → N := fun t ↦ (γ t).val
  have hcurve : ContinuousOn curve (Ico 0 T) :=
    continuous_subtype_val.comp_continuousOn hγ
  have hzero : curve 0 = y := congrArg Subtype.val hγzero
  have hcap : ∀ t ∈ Ico 0 T, ‖normal.map (curve t) - normal.map y‖ < 1 :=
    fun t _ ↦ (γ t).property
  have hproj : ∀ t ∈ Ico 0 T,
      f.projectedBoundary normal y (curve t) = f.projectedBoundary normal y y + t • w :=
    hprojected
  obtain ⟨hderiv, hspeed⟩ := f.affineProjectedLift_derivative_data normal y
    (f.projectedBoundary normal y y) w hcurve hcap hproj (uniqueDiffOn_Ico 0 T) hw
  have hprefix : ∀ u ∈ Ico 0 T, ∀ t ∈ Icc 0 u,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 u) t
        (projectedLiftDerivative curve (Ico 0 T) t) := by
    intro u hu t ht
    apply (hderiv t ⟨ht.1, ht.2.trans_lt hu.2⟩).mono
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt hu.2⟩
  have hspeed' : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t)
        (projectedLiftDerivative curve (Ico 0 T) t 1)‖ ≤ 1 := by
    intro t ht
    rw [hzero]
    exact hspeed t ht
  obtain ⟨z, hz⟩ := hcurvature.projectedPath_exists_ambientEndpoint hR hTpos hT
    hprefix hspeed'
  have hquarter : ∀ t ∈ Ioo 0 T,
      ‖normal.map (curve t) - normal.map y‖ ≤ (1 : ℝ) / 4 := by
    intro t ht
    have h := hcurvature.projectedPath_normalVariation hR (ht.2.le.trans hT)
      (hprefix t ⟨ht.1.le, ht.2⟩)
      (fun s hs ↦ hspeed' s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1.le, le_rfl⟩
    simpa only [hzero] using h
  obtain ⟨x, ⟨hx, _, hxcap⟩, _⟩ := f.existsUnique_boundaryEndpoint_in_cap normal y
    hTpos (hcurve.mono Ioo_subset_Ico_self) hz hquarter
  let xcap : normalCap normal y := ⟨x, mem_normalCap_of_le_quarter normal hxcap⟩
  refine ⟨xcap, tendsto_subtype_rng.mpr hx, ?_⟩
  change f.projectedBoundary normal y x = f.projectedBoundary normal y y + T • w
  apply f.endpoint_projectedBoundary_eq_of_tendsto normal y hx
  have hline : Continuous (fun t : ℝ ↦ f.projectedBoundary normal y y + t • w) := by
    fun_prop
  apply ((hline.tendsto T).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ico_mem_nhdsLT hTpos] with t ht
  exact (hproj t ht).symm

end ExtendibilityPaper.Geometry.ImmersedRegion
