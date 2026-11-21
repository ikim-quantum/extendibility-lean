import ExtendibilityPaper.SectionNine.HairpinRoundSourceLabels
import ExtendibilityPaper.SectionNine.HairpinPlacedTameBridge
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSeparation
import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube

/-! # The marked ends of the fixed model after dilation -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open ExtendibilityPaper.Geometry Hairpin BridgeSpine TameParameterSpace BridgeFrame
variable {d : ℕ}
local notation "V" => Hairpin.Ambient d
variable (S : BridgeShape d)

theorem BridgeShape.normalized_outer_gap :
    ∀ x∈(S.outerDisk false).image, ∀ y∈(S.outerDisk true).image, 2<dist x y := by
  have h := S.physical_filling_gap 1 one_pos S.outerDisk (fun i w hw => by
    obtain ⟨z,tag,pos⟩ := S.narrow_ring_range i ⟨(S.outerDisk i).isClosed_image.frontier_subset hw,
      fun interiorHole => hw.2 (S.disks_nested i (interior_subset interiorHole))⟩
    exact ⟨z.val.2,by simpa [BridgeShape.ringMap,tag] using pos⟩)
  simpa using h

theorem BridgeShape.common_outer_radius : ∃ α : ℝ, 0<α ∧ ∀ i, (S.outerDisk i).IsTameBoundary α := by
  have rad (i : Bool) := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => S.outerDisk i)
    ((S.outerDisk i).map.contMDiff.comp contMDiff_snd)
  choose a ha tame using rad
  let α := min (a false) (a true)
  have pos : 0<α := lt_min (ha false) (ha true)
  exact ⟨α,pos,fun i => (tame i 0).mono pos (by cases i; exact min_le_left _ _; exact min_le_right _ _)⟩

variable (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_pos : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_pos
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

theorem scaled_model_face_labels (s : ℝ) (hs : 0<s) {R Q : ℝ} (hq : 0<Q) (fit : Q ≤ s*R) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∀ (p : Point (j).boundary R),
    (∀ i, p.f.map '' {x | x.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
      InjOn p.f.map {x | x.val∈sphere (if i then v else u) r}) →
    (∀ i, ∃ U : Set X, IsOpen U ∧ {x | x.val∈sphere (if i then v else u) r} ⊆ U ∧
      InjOn p.f.map U ∧ MapsTo p.f.map U (S.outerDisk i).image) →
    let q := (Point.similarity 0 s hs (LinearIsometryEquiv.refl ℝ _) p).restrictScale hq fit
    ∃ a : OuterFaceLabels j q u v r (fun i => (S.outerDisk i).similarity 0 s hs (LinearIsometryEquiv.refl ℝ _)),
      ∀ i, range (a.label i)={n | n.val∈sphere (if i then v else u) r} := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  intro p faces inward q
  let e := ambientSimilarity (0:V) s hs (LinearIsometryEquiv.refl ℝ _)
  have physical : (q.f.map : X → V)=e ∘ p.f.map := rfl
  apply round_source_outer_labels u v hu hv sep hr small _ q
  · intro i
    rw [physical,image_comp, (faces i).1, SmoothDiskEmbedding.similarity,
      SmoothDiskEmbedding.postcompose_image]
    constructor
    · exact (e.toHomeomorph.image_frontier _)
    · exact e.injective.injOn.comp (faces i).2 (mapsTo_univ _ _)
  · intro i
    obtain ⟨U,op,sub,_,into⟩ := inward i
    refine ⟨U,op,sub,fun x hx => ?_⟩
    rw [physical,SmoothDiskEmbedding.similarity,SmoothDiskEmbedding.postcompose_image]
    exact mem_image_of_mem e (into hx)

end ExtendibilityPaper.SectionNine.HairpinJoin
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.scaled_model_face_labels
