import ExtendibilityPaper.SectionNine.BridgeCappedDiskRecognition
import ExtendibilityPaper.SectionNine.BridgeSpineOverlappingEndpoints

/-! Construct the material chart required by Lemma 9.4 from an embedded
realization of the capped body and its two labeled cap disks. -/
noncomputable section
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

/-- The cap disks are material caps. Their images in this auxiliary
embedding are independent of the physical fillings of the immersed ends. -/
theorem chart_from_capped_disk (hd : 2≤d) (p : Point b R) (physical : Bool → SmoothDiskEmbedding d)
    (j : ImmersedRegion d M N) (injective : Injective j.map)
    (body : SmoothDiskEmbedding d) (cap : Bool → SmoothDiskEmbedding d)
    (inside : ∀ i, (cap i).image ⊆ interior body.image)
    (apart : Disjoint (cap false).image (cap true).image)
    (cut : range j.map=body.image \ (interior (cap false).image ∪ interior (cap true).image))
    (label : Bool → RoundBall.Boundary d → N) (continuous : ∀ i, Continuous (label i))
    (opens : ∀ i, IsOpen (range (label i))) (marked : ∀ i, b.inclusion '' range (label i)=j.map ⁻¹' (cap i).image)
    (face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (physical i).image)
    (embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i))
    (inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(physical i).image)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ k : ImmersedRegion d M N, Injective k.map ∧ range k.map=roundSource u v r ∧
      ∃ labels : OuterFaceLabels k p u v r physical, labels.label=label := by
  let B := SmoothDiskEmbedding.round (0:Ambient d) 3 (by norm_num)
  let c (i : Bool) := if i then v else u
  let C (i : Bool) := SmoothDiskEmbedding.round (c i) r hr
  have bm : B.image=closedBall 0 3 := SmoothDiskEmbedding.round_image _ _ _
  have cm i : (C i).image=closedBall (c i) r := SmoothDiskEmbedding.round_image _ _ _
  obtain ⟨D,whole,both⟩ := capped_pair_placement hd body B cap C inside (by
    intro i
    rw [bm,cm,interior_closedBall _ (by norm_num : (3:ℝ)≠0)]
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    cases i <;> dsimp [c] <;> linarith) apart (by
      rw [cm,cm]; apply closedBall_disjoint_closedBall
      change r+r < dist u v; linarith)
  have injD : Injective (D : Ambient d → Ambient d) := D.injective
  let k := j.postcompose D
  have holes i : D '' interior (cap i).image = ball (c i) r := by
    change D.toHomeomorph '' interior _ = _
    rw [D.toHomeomorph.image_interior]; change interior (D '' (cap i).image)=_
    rw [both,cm,interior_closedBall _ hr.ne']
  refine ⟨k,D.injective.comp injective,?_,⟨label,continuous,opens,?_,face,embedded,inward⟩,rfl⟩
  · rw [ImmersedRegion.postcompose_range,cut,image_sdiff injD,image_union,holes,holes,whole,bm]
    rfl
  · intro i
    rw [marked]
    change j.map ⁻¹' (cap i).image=(D ∘ j.map) ⁻¹' closedBall (c i) r
    rw [← cm,← both,preimage_comp,injD.preimage_image]

end ExtendibilityPaper.SectionNine.BridgeSpine
