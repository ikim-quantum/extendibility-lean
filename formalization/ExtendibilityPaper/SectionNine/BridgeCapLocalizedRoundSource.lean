import ExtendibilityPaper.SectionNine.BridgeCapLocalRoundingSupport
import ExtendibilityPaper.SectionNine.BridgeCappedDiskRecognition
import ExtendibilityPaper.SectionNine.BridgeCapRoundedMaterialSource

/-! Remove the two physical outer-boundary caps in the open material
atlas and obtain the marked round source of the bridge deformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- A disk realization of the capped body determines a single global
coordinate change on the punctured source and on both original labels. -/
theorem StandardAttachment.identify_rounded_source {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph P V} (S : StandardAttachment F G c)
    {Ω : Set P} (D : V ≃ₘ[ℝ] P) (bodyD : D '' closedBall 0 1=Ω)
    (inside : ∀ i, S.placement i '' closedBall 0 (1/2) ⊆ interior Ω)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ Z : P ≃ₘ[ℝ] V, Z '' (Ω \ (interior (S.placement false '' closedBall 0 (1/2)) ∪
        interior (S.placement true '' closedBall 0 (1/2))))=roundSource u v r ∧
      ∀ i, (Z ∘ S.annulus i) '' frontier (F i).image=sphere (if i then v else u) r := by
  have apart := distalCapPatch_disjoint.mono (S.holes_away false) (S.holes_away true)
  let A (i : Bool) := (S.placement i).trans D.symm
  let B := SmoothDiskEmbedding.round (0:V) 1 zero_lt_one
  let B' := SmoothDiskEmbedding.round (0:V) 3 (by norm_num)
  let H (i : Bool) := (SmoothDiskEmbedding.round (0:V) (1/2) (by norm_num)).postcompose (A i)
  let q (i : Bool) := if i then v else u
  let H' (i : Bool) := SmoothDiskEmbedding.round (q i) r hr
  let K (i : Bool) := S.placement i '' closedBall 0 (1/2)
  have b0 : B.image=closedBall 0 1 := SmoothDiskEmbedding.round_image _ _ _
  have b3 : B'.image=closedBall 0 3 := SmoothDiskEmbedding.round_image _ _ _
  have hi (i : Bool) : (H i).image=D.symm '' K i := by
    rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image]; exact image_comp (⇑D.symm) (⇑(S.placement i)) _
  have hi' (i : Bool) : (H' i).image=closedBall (q i) r := SmoothDiskEmbedding.round_image _ _ _
  have undo : D.symm '' Ω=closedBall 0 1 := by
    rw [←bodyD]
    rw [←image_comp,show D.symm ∘ D=id from funext D.symm_apply_apply,image_id]
  have sub (i : Bool) : (H i).image ⊆ interior B.image := by
    rw [hi,b0,←undo]
    exact (image_mono (inside i)).trans_eq (D.symm.toHomeomorph.image_interior Ω)
  have dis : Disjoint (H false).image (H true).image := by
    rw [hi,hi]; exact (disjoint_image_iff (f:=⇑D.symm) D.symm.injective).mpr apart
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨J,body,holes⟩ := capped_pair_placement hd B B' H H' sub (by
    intro i; rw [b3,hi',interior_closedBall _ (by norm_num : (3:ℝ)≠0)]
    apply closedBall_subset_ball'; rw [dist_zero_right]; cases i <;> dsimp [q] <;> linarith) dis (by
      rw [hi',hi']; apply closedBall_disjoint_closedBall; change r+r<dist u v; linarith)
  let Z := D.symm.trans J
  have full : Z '' Ω=closedBall 0 3 := by rw [show Z '' Ω=J '' (D.symm '' Ω) from image_comp (⇑J) (⇑D.symm) Ω,undo,←b0,body,b3]
  have labeled (i : Bool) : Z '' K i=closedBall (q i) r := by
    rw [show Z '' K i=J '' (D.symm '' K i) from image_comp (⇑J) (⇑D.symm) (K i),←hi,holes,hi']
  have intK (i : Bool) : Z '' interior (K i)=ball (q i) r := by
    change Z.toHomeomorph '' interior _=_
    rw [Z.toHomeomorph.image_interior]; change interior (Z '' K i)=_
    rw [labeled,interior_closedBall _ hr.ne']
  refine ⟨Z,?_,?_⟩
  · change Z '' (Ω \ (interior (K false) ∪ interior (K true)))=_
    rw [image_sdiff (f:=⇑Z) Z.injective,image_union,intK,intK,full]; rfl
  · intro i; rw [image_comp,S.outer_label]
    change Z.toHomeomorph '' frontier (K i)=_
    rw [Z.toHomeomorph.image_frontier]; change frontier (Z '' K i)=_
    rw [labeled,frontier_closedBall _ hr.ne']

/-- Choose a smoothing within any prescribed rim neighborhood and a single
global coordinate change taking the resulting material bridge to the round
two-hole source. It matches the labels of the original physical outer spheres. -/
theorem StandardAttachment.localized_round_source {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph P V} (S : StandardAttachment F G c)
    (U : Set P) (op : IsOpen U) (rims : attachingRims m⊆U)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ (Ω : Set P) (Z : P ≃ₘ[ℝ] V), Ω⊆S.capOpen false ∪ S.capOpen true ∪ S.tubeOpen ∧
      (∀ p∉U, (p∈Ω ↔ p∈handleBody m)) ∧
      Z '' (Ω \ (interior (S.placement false '' closedBall 0 (1/2)) ∪
        interior (S.placement true '' closedBall 0 (1/2))))=roundSource u v r ∧
      ∀ i, (Z ∘ S.annulus i) '' frontier (F i).image=sphere (if i then v else u) r := by
  obtain ⟨D,dom,agree,inside,_⟩ := S.rounded_disk U op rims
  obtain ⟨Z,cut,labels⟩ := S.identify_rounded_source D rfl inside u v hu hv sep hr small
  exact ⟨_,Z,dom,agree,cut,labels⟩

/-- A previously specified transverse rounding also gives the marked round
source. Its two holes are determined by the original physical annuli. -/
theorem StandardAttachment.transverse_round_source {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph P V} (S : StandardAttachment F G c)
    {Ω : Set P} (R : TransverseSeamRounding m Ω)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ Z : P ≃ₘ[ℝ] V, Z '' (Ω \ (interior (S.placement false '' closedBall 0 (1/2)) ∪
        interior (S.placement true '' closedBall 0 (1/2))))=roundSource u v r ∧
      ∀ i, (Z ∘ S.annulus i) '' frontier (F i).image=sphere (if i then v else u) r := by
  obtain ⟨D,H,eq,_,_,_⟩ := disk_of_transverse_seam_rounding Ω R.compact R.width_pos R.width_le
    R.outside R.defining R.smooth R.section_mem R.center R.outward
  refine S.identify_rounded_source (D.trans H) eq (fun i => (S.holes_away i).trans ?_) u v hu hv sep hr small
  exact distalCapPatch_inside Ω (fun t x h => R.outside t x (R.width_le.trans h)) i

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
