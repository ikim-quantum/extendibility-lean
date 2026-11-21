import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube
import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance

/-! Every smooth outer filling has a smooth signed inward depth on a
neighborhood of its whole boundary, with unit differential and literal
distance to the boundary from the inside. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

theorem smooth_disk_depth (F : SmoothDiskEmbedding d) :
    ∃ (D : Ambient d → ℝ) (U : Set (Ambient d)), ContDiff ℝ ∞ D ∧ IsOpen U ∧ frontier F.image ⊆ U ∧
      (∀ z∈frontier F.image, D z=0) ∧ (∀ z∈U, ‖fderiv ℝ D z‖=1) ∧
      (∀ z∈U, 0≤D z ↔ z∈F.image) ∧ ∀ z∈U, z∈F.image → D z=infDist z (frontier F.image) := by
  obtain ⟨a,ha,ht⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F)
    (F.map.contMDiff.comp contMDiff_snd)
  obtain ⟨_,n,curv,tube⟩ := ht 0
  let D₀ := F.outwardSignedDistance n ha tube
  let K := range F.boundaryMap
  let V := thickening a K
  have sub : K⊆V := self_subset_thickening ha _
  have sm : ContDiffOn ℝ ∞ D₀ V := F.contDiffOn_outwardSignedDistance n ha tube curv
  obtain ⟨D,sD,eq⟩ := compact_extension_on_open isOpen_thickening F.isCompact_boundary sub sm.neg
  obtain ⟨W,hW,hKW,hWD⟩ := mem_nhdsSet_iff_exists.mp eq
  let U := W∩V
  have iu : IsOpen U := hW.inter isOpen_thickening
  have inU : frontier F.image⊆U := by rw [←F.boundaryMap_range_eq_frontier]; exact fun z hz => ⟨hKW hz,sub hz⟩
  have he (z : Ambient d) (hu : z∈U) : D z = -D₀ z := hWD hu.1
  have nonneg (z : Ambient d) (hu : z∈U) : 0≤D z ↔ z∈F.image := by
    rw [he z hu,neg_nonneg]
    exact (F.mem_image_iff_outwardSignedDistance_nonpos n ha tube hu.2).symm
  have dep (z : Ambient d) (hu : z∈U) (hz : z∈F.image) : D z=infDist z (frontier F.image) := by
    rw [←F.abs_outwardSignedDistance n ha tube hu.2,he z hu]
    exact (abs_of_nonpos ((F.mem_image_iff_outwardSignedDistance_nonpos n ha tube hu.2).mp hz)).symm
  refine ⟨D,U,sD,iu,inU,fun z hz => ?_,fun z hz => ?_,nonneg,dep⟩
  · rw [dep z (inU hz) (F.isClosed_image.closure_eq ▸ frontier_subset_closure hz),infDist_zero_of_mem hz]
  · have eu : D=ᶠ[𝓝 z] -D₀ := Filter.mem_of_superset (iu.mem_nhds hz) (fun x hx => he x hx)
    rw [eu.fderiv_eq,fderiv_neg,norm_neg]
    exact F.norm_fderiv_signedNormalHeight _ _ (F.outwardNormal_curvatureBound n ha tube curv) hz.2

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.smooth_disk_depth
