import ExtendibilityPaper.SectionNine.BridgeManuscriptSectorNonempty
import ExtendibilityPaper.SectionNine.ReverseBrouwer

/-! The separate and joint conclusions of Theorem 9.11 at the dimension-dependent
scale ratios. The separation in the joint conclusion is tested directly on the
two physical fillings. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar
  ImmersedConstraints
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {R : ℝ}
variable {Ma Na : Type*} [TopologicalSpace Ma] [ChartedSpace (EuclideanHalfSpace (d+2)) Ma]
  [TopologicalSpace Na] [ChartedSpace (Geometry.Ambient ((d+2)-1)) Na] [CompactSpace Na]

/-- The separate sector is nonempty for any two ends. If the distance between
every pair of points in their fillings exceeds `16r`, the joint sector is
nonempty as well. The two scale ratios depend only on the dimension. -/
theorem bridge_sectors_at_dimension_scales (p : Point b R) (round : HasRoundChart (d+2) M)
    (A : StandardEnds p.f) (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    {micro r : ℝ} (hm : 0 < micro) (hr : 0 < r)
    (microScale : micro ≤ ((MainScales.constants (d+2)).microscopic/4)*r)
    (sq : r ≤ (MainScales.constants (d+2)).macroscopic*(R/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : R/8 ≤ R)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0 ≤ 8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' A.outerSphere i
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      ((∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, 16*r < dist x y) →
        GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  have four : 4*micro ≤ (MainScales.constants (d+2)).microscopic*r := by
    linarith only [microScale]
  have small : micro ≤ (MainScales.constants (d+2)).microscopic*r := by linarith
  have step := ReverseBrouwer.step_of_fourfold four
  obtain ⟨⟨x,y⟩, hxy, least⟩ := ((A.outer false).isCompact_image.prod
    (A.outer true).isCompact_image).exists_isMinOn
    (((A.outer false).interior_image_nonempty.mono interior_subset).prod
      ((A.outer true).interior_image_nonempty.mono interior_subset))
    (continuous_fst.dist continuous_snd).continuousOn
  have bound (z) (hz : z ∈ (A.outer false).image) (w) (hw : w ∈ (A.outer true).image) :
      dist x y ≤ dist z w := (isMinOn_iff.mp least) (z,w) ⟨hz,hw⟩
  obtain ⟨separate,joint⟩ := manuscript_bridge_sector_nonempty p round A ann annRange
    annTame fill dist_nonneg bound hr hm sq H σ ext small step D dim
  exact ⟨separate,fun gap => joint (gap x hxy.1 y hxy.2)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.bridge_sectors_at_dimension_scales
