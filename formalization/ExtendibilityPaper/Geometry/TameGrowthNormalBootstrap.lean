import ExtendibilityPaper.Geometry.TameGrowthProjection
import ExtendibilityPaper.Geometry.TameGrowthNormalVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# A normal-cap bootstrap for lifted projection paths

The factor-two inverse derivative estimate initially applies only while the
normal stays in a half-radius cap. A first-crossing argument removes that
conditional assumption: a unit-speed projected path of time at most `R/8`
stays in the quarter cap. This is the quantitative obstruction to breakdown
of a local graph branch before the required radius.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- A continuous trajectory cannot reach the larger barrier if every prefix
inside that barrier improves the endpoint to a strictly smaller bound. -/
theorem continuous_prefix_bootstrap {φ : ℝ → ℝ} {T small large : ℝ}
    (hcont : ContinuousOn φ (Icc 0 T)) (hstart : φ 0 < large)
    (hgap : small < large)
    (hprefix : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, φ s ≤ large) → φ t ≤ small) :
    ∀ t ∈ Icc 0 T, φ t ≤ small := by
  have hbelow : ∀ t ∈ Icc 0 T, φ t < large := by
    intro t ht
    by_contra hbad
    have hcross : large ∈ φ '' Icc 0 t :=
      intermediate_value_Icc ht.1
        (hcont.mono (Icc_subset_Icc le_rfl ht.2)) ⟨hstart.le, le_of_not_gt hbad⟩
    have hclosed : IsClosed (Icc 0 t ∩ φ ⁻¹' {large}) :=
      (hcont.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hcompact : IsCompact (Icc 0 t ∩ φ ⁻¹' {large}) :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    have hnonempty : (Icc 0 t ∩ φ ⁻¹' {large}).Nonempty := by
      obtain ⟨s, hs, hφ⟩ := hcross
      exact ⟨s, hs, hφ⟩
    obtain ⟨u, hu⟩ := hcompact.exists_isLeast hnonempty
    have hu0 : 0 ≤ u := hu.1.1.1
    have hut : u ≤ t := hu.1.1.2
    have hφu : φ u = large := hu.1.2
    have hcap : ∀ s ∈ Icc 0 u, φ s ≤ large := by
      intro s hs
      by_contra hsbad
      have hslarge : large < φ s := lt_of_not_ge hsbad
      obtain ⟨v, hv, hφv⟩ := intermediate_value_Icc hs.1
        (hcont.mono (Icc_subset_Icc le_rfl (hs.2.trans (hut.trans ht.2))))
        ⟨hstart.le, hslarge.le⟩
      have huv : u ≤ v := hu.2 ⟨⟨hv.1, hv.2.trans (hs.2.trans hut)⟩, hφv⟩
      have hsu : s = u := le_antisymm hs.2 (huv.trans hv.2)
      rw [hsu, hφu] at hslarge
      exact (lt_irrefl _ hslarge)
    have himproved := hprefix u ⟨hu0, hut.trans ht.2⟩ hcap
    rw [hφu] at himproved
    exact (not_le_of_gt hgap) himproved
  intro t ht
  exact hprefix t ht (fun s hs => (hbelow s ⟨hs.1, hs.2.trans ht.2⟩).le)

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- A differentiable lift of a unit-speed projected path cannot leave the
normal quarter cap within time `R/8`. No normal-cap assumption is needed. -/
theorem CurvatureBound.projectedPath_normalVariation
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (hT : T ≤ R/8)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hprojected : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t) (curveDerivative t 1)‖ ≤ 1) :
    ∀ t ∈ Icc 0 T, ‖normal.map (curve t) - normal.map (curve 0)‖ ≤ (1:ℝ)/4 := by
  apply continuous_prefix_bootstrap (large := (1:ℝ)/2)
  · intro t ht
    exact (((normalCurve_hasDerivWithinAt normal (hcurve t ht)).continuousWithinAt).sub_const
      (normal.map (curve 0))).norm
  · simp
  · norm_num
  · intro t ht hcap
    have hcurve' : ∀ s ∈ Icc 0 t,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 t) s (curveDerivative s) := by
      intro s hs
      exact (hcurve s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2)
    apply hcurvature.normalVariation_le_quarter hR hcurve' ?_ (ht.2.trans hT)
      ⟨ht.1, le_rfl⟩
    intro s hs
    have hfactor := f.boundaryDerivative_norm_le_two_mul_projected normal
      (curve 0) (curve s) (hcap s (Ico_subset_Icc_self hs)) (curveDerivative s 1)
    have hproj := hprojected s ⟨hs.1, hs.2.trans_le ht.2⟩
    linarith

end ImmersedRegion
end ExtendibilityPaper.Geometry
