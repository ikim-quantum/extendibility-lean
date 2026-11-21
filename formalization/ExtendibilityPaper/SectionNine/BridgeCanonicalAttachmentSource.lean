import ExtendibilityPaper.SectionNine.BridgeReferenceAtlasIndependence
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothRegion
import ExtendibilityPaper.SectionNine.BridgeCappedDiskRecognition
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! The smooth source of a punctured three-disk attachment.

The model source is the round ball of radius three without two open round
balls of radius one quarter, with the smooth structure of a regular
sublevel. Its boundary is the outer sphere and the two hole spheres.

One diffeomorphism `modelPlacement` of the ambient space maps the closed
unit ball onto the ball of radius three and the two fixed physical holes
`refPhysicalHole m i` of the round reference onto the two round holes. Its
inverse on the model source is a smooth embedding onto the unit ball
without the interiors of the physical holes. This is
`canonicalPresentation`, a punctured presentation of the model source whose
body is the round unit ball and whose holes are the physical holes.

For a matching `M` of an attachment onto the reference which sends each
hole of an end onto the round model hole, the placement of the punctured
attachment followed by `modelPlacement` is a homeomorphism `materialChart`
of the punctured attachment onto the model source. Read through this global
chart, the map of the canonical presentation is the placement `M.ballPoint`
of the attachment in the round ball, and each labeled hole boundary is the
boundary sphere of the model hole with the same label.

The smooth structure of the punctured attachment is the one transported by
`materialChart` from the model source. No charted space structure is put on
the quotient type itself. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-! The model source. -/

/-- The axis through the two holes of the model source. -/
def modelAxis (m : ℕ) : Ambient (m+1) := RoundBall.e0 (m+1)

theorem norm_modelAxis : ‖modelAxis m‖ = 1 := RoundBall.norm_e0 (m+1)

theorem modelAxis_sep : 2 ≤ dist (modelAxis m) (-modelAxis m) := by
  rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ (modelAxis m),norm_smul,norm_modelAxis]
  norm_num

/-- The function whose strict sublevel is the union of the two open holes. -/
def modelHoleFunction (m : ℕ) : Ambient (m+1) → ℝ :=
  HairpinJoin.holeFunction (modelAxis m) (-modelAxis m) (1/4)

theorem contDiff_modelHoleFunction : ContDiff ℝ ∞ (modelHoleFunction m) :=
  HairpinJoin.holeFunction_smooth _ _ _

theorem modelHole_subset : {z : V | modelHoleFunction m z ≤ 0} ⊆ ball (0:V) 3 :=
  HairpinJoin.holeFunction_hole (by rw [norm_modelAxis]) (by rw [norm_neg,norm_modelAxis])
    modelAxis_sep (by norm_num) (by norm_num)

theorem modelHole_regular (z : {z : V | modelHoleFunction m z = 0}) :
    0 < ‖fderiv ℝ (modelHoleFunction m) z.val‖ :=
  HairpinJoin.holeFunction_regular modelAxis_sep (by norm_num) (by norm_num) z

/-- The model source: the round ball of radius three with two round holes. -/
abbrev ModelSource (m : ℕ) :=
  SmoothHoledBall.Source (modelHoleFunction m) 0 (0 : Ambient (m+1)) 3

/-- The boundary of the model source. -/
abbrev ModelBoundary (m : ℕ) :=
  SmoothHoledBall.Boundary (modelHoleFunction m) 0 (0 : Ambient (m+1)) 3

instance modelSourceChartedSpace : ChartedSpace (EuclideanHalfSpace (m+1)) (ModelSource m) :=
  SmoothHoledBall.sourceChartedSpace contDiff_modelHoleFunction (by norm_num) modelHole_subset
    modelHole_regular

instance modelBoundaryChartedSpace : ChartedSpace (Ambient ((m+1)-1)) (ModelBoundary m) :=
  SmoothHoledBall.boundaryChartedSpace contDiff_modelHoleFunction (by norm_num) modelHole_subset
    modelHole_regular

instance modelSource_isManifold : IsManifold (𝓡∂ (m+1)) ∞ (ModelSource m) :=
  SmoothHoledBall.source_isManifold contDiff_modelHoleFunction (by norm_num) modelHole_subset
    modelHole_regular

instance modelBoundary_isManifold : IsManifold (𝓡 ((m+1)-1)) ∞ (ModelBoundary m) :=
  SmoothHoledBall.boundary_isManifold contDiff_modelHoleFunction (by norm_num) modelHole_subset
    modelHole_regular

instance modelSource_compact : CompactSpace (ModelSource m) :=
  isCompact_iff_compactSpace.mp
    (SmoothHoledBall.isCompact_source contDiff_modelHoleFunction (by norm_num) modelHole_subset)

/-- The model source with its boundary, under the literal inclusion. -/
def modelRegion (m : ℕ) : ImmersedRegion (m+1) (ModelSource m) (ModelBoundary m) :=
  SmoothHoledBall.immersedRegion contDiff_modelHoleFunction (by norm_num) modelHole_subset
    modelHole_regular

theorem modelRegion_map (z : ModelSource m) : (modelRegion m).map z = z.val := rfl

/-- The center of the model hole with label `i`. -/
def modelCenter (m : ℕ) (i : Bool) : Ambient (m+1) := bif i then -modelAxis m else modelAxis m

theorem norm_modelCenter (i : Bool) : ‖modelCenter m i‖ = 1 := by
  cases i
  · exact norm_modelAxis
  · change ‖-modelAxis m‖ = 1
    rw [norm_neg,norm_modelAxis]

/-- The model source as a set. -/
theorem modelSource_eq :
    {z : V | SmoothHoledBall.definingFunction (modelHoleFunction m) 0 (0:V) 3 z ≤ 0} =
      closedBall (0:V) 3 \ (ball (modelCenter m false) (1/4) ∪ ball (modelCenter m true) (1/4)) := by
  rw [SmoothHoledBall.sublevel_eq (by norm_num) modelHole_subset]
  congr 1
  ext z
  exact (HairpinJoin.holeFunction_sign modelAxis_sep (by norm_num) (by norm_num) z).2.1

/-- The closed model hole with label `i`. -/
def modelHole (m : ℕ) (i : Bool) : SmoothDiskEmbedding (m+1) :=
  SmoothDiskEmbedding.round (modelCenter m i) (1/4) (by norm_num)

theorem modelHole_image (i : Bool) : (modelHole m i).image = closedBall (modelCenter m i) (1/4) :=
  SmoothDiskEmbedding.round_image _ _ _

variable [NeZero m]

/-- One ambient diffeomorphism maps the unit ball onto the model ball and
the two physical holes of the round reference onto the two model holes. -/
theorem exists_modelPlacement :
    ∃ A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1), A '' closedBall (0:V) 1 = closedBall (0:V) 3 ∧
      ∀ i, A '' (refPhysicalHole m i).image = closedBall (modelCenter m i) (1/4) := by
  have hd : 2 ≤ m+1 := Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  have inside' : ∀ i, (modelHole m i).image ⊆
      interior (SmoothDiskEmbedding.round (0:V) 3 (by norm_num)).image := by
    intro i
    rw [modelHole_image,SmoothDiskEmbedding.round_image,
      interior_closedBall _ (by norm_num : (3:ℝ) ≠ 0)]
    intro z hz
    rw [mem_ball_zero_iff]
    have := mem_closedBall.mp hz
    rw [dist_eq_norm] at this
    have tri := norm_sub_norm_le z (modelCenter m i)
    rw [norm_modelCenter] at tri
    linarith
  have apart' : Disjoint (modelHole m false).image (modelHole m true).image := by
    rw [modelHole_image,modelHole_image]
    apply closedBall_disjoint_closedBall
    have := modelAxis_sep (m:=m)
    change 1/4+1/4 < dist (modelAxis m) (-modelAxis m)
    linarith
  obtain ⟨A,body,holes⟩ := capped_pair_placement hd
    (SmoothDiskEmbedding.round (0:V) 1 one_pos) (SmoothDiskEmbedding.round (0:V) 3 (by norm_num))
    (refPhysicalHole m) (modelHole m) refPhysicalHole_inside inside' refPhysicalHole_apart apart'
  rw [SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image] at body
  exact ⟨A,body,fun i => (holes i).trans (modelHole_image i)⟩

/-- The chosen ambient diffeomorphism onto the model. -/
def modelPlacement (m : ℕ) [NeZero m] : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1) :=
  (exists_modelPlacement (m:=m)).choose

theorem modelPlacement_ball : modelPlacement m '' closedBall (0:V) 1 = closedBall (0:V) 3 :=
  (exists_modelPlacement (m:=m)).choose_spec.1

theorem modelPlacement_hole (i : Bool) :
    modelPlacement m '' (refPhysicalHole m i).image = closedBall (modelCenter m i) (1/4) :=
  (exists_modelPlacement (m:=m)).choose_spec.2 i

/-- The unit ball without the interiors of the physical holes is mapped
onto the model source. -/
theorem modelPlacement_region :
    modelPlacement m '' (closedBall (0:V) 1 \ (interior (refPhysicalHole m false).image ∪
      interior (refPhysicalHole m true).image)) =
      {z : V | SmoothHoledBall.definingFunction (modelHoleFunction m) 0 (0:V) 3 z ≤ 0} := by
  have int (i : Bool) : modelPlacement m '' interior (refPhysicalHole m i).image =
      ball (modelCenter m i) (1/4) := by
    change (modelPlacement m).toHomeomorph '' interior (refPhysicalHole m i).image = _
    rw [(modelPlacement m).toHomeomorph.image_interior]
    change interior (modelPlacement m '' (refPhysicalHole m i).image) = _
    rw [modelPlacement_hole,interior_closedBall _ (by norm_num : (1/4:ℝ) ≠ 0)]
  have inj : Injective (fun z : V => modelPlacement m z) := (modelPlacement m).injective
  rw [modelSource_eq]
  change (fun z : V => modelPlacement m z) '' _ = _
  rw [image_sdiff inj,image_union]
  change modelPlacement m '' closedBall (0:V) 1 \ (modelPlacement m ''
    interior (refPhysicalHole m false).image ∪ modelPlacement m ''
    interior (refPhysicalHole m true).image) = _
  rw [modelPlacement_ball,int false,int true]

/-! The canonical presentation. -/

/-- The canonical punctured presentation of the model source: the inverse
of the model placement embeds it onto the round unit ball without the
interiors of the two physical holes. -/
def canonicalPresentation (m : ℕ) [NeZero m] :
    PuncturedPresentation (m+1) (ModelSource m) (ModelBoundary m) where
  j := (modelRegion m).postcompose (modelPlacement m).symm
  injective := fun a b h => Subtype.ext ((modelPlacement m).symm.injective h)
  body := SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 one_pos
  hole := refPhysicalHole m
  inside := refPhysicalHole_inside
  apart := refPhysicalHole_apart
  occupied := by
    rw [SmoothDiskEmbedding.round_image]
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      have mem : z.val ∈ modelPlacement m '' (closedBall (0:Ambient (m+1)) 1 \
          (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image)) := by
        rw [modelPlacement_region]
        exact z.property
      obtain ⟨w,hw,e⟩ := mem
      change (modelPlacement m).symm z.val ∈ _
      rw [←e,Diffeomorph.symm_apply_apply]
      exact hw
    · intro w hw
      have mem : modelPlacement m w ∈ {z : Ambient (m+1) | SmoothHoledBall.definingFunction
          (modelHoleFunction m) 0 (0:Ambient (m+1)) 3 z ≤ 0} := by
        rw [←modelPlacement_region]
        exact ⟨w,hw,rfl⟩
      refine ⟨⟨modelPlacement m w,mem⟩,?_⟩
      change (modelPlacement m).symm (modelPlacement m w) = w
      rw [Diffeomorph.symm_apply_apply]

theorem canonicalPresentation_map (z : ModelSource m) :
    (canonicalPresentation m).j.map z = (modelPlacement m).symm z.val := rfl

theorem canonicalPresentation_boundary :
    (canonicalPresentation m).j.boundary = (modelRegion m).boundary := rfl

/-! The global chart of a punctured attachment. -/

section Chart
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
  (M : BallMatch f (refMiddle m) h (refEnd m)) {X : Bool → SmoothDiskEmbedding (m+1)}

theorem range_modelPlacement_puncturedPoint (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image) :
    range (fun q : ↥(Attachment.punctured f h X) => modelPlacement m (M.puncturedPoint X q)) =
      {z : V | SmoothHoledBall.definingFunction (modelHoleFunction m) 0 (0:V) 3 z ≤ 0} := by
  have r := M.range_puncturedPoint (Y:=fun _ => refModelHole m) insideX
    (fun _ => refModelHole_inside) holes
  rw [SmoothDiskEmbedding.round_image] at r
  rw [←modelPlacement_region,range_comp' (modelPlacement m) (M.puncturedPoint X),r]
  rfl

/-- The global chart of the punctured attachment onto the model source:
the placement in the round ball followed by the model placement. -/
def materialChart (insideX : ∀ i, (X i).image ⊆ ball (0 : Ambient (m+1)) 1)
    (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image) :
    ↥(Attachment.punctured f h X) ≃ₜ ModelSource m :=
  (((modelPlacement m).toHomeomorph.isEmbedding.comp
    (M.isEmbedding_puncturedPoint (X:=X))).toHomeomorph).trans
    (Homeomorph.setCongr (range_modelPlacement_puncturedPoint M insideX holes))

theorem materialChart_val (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image)
    (q : ↥(Attachment.punctured f h X)) :
    (materialChart M insideX holes q).val = modelPlacement m (M.ballPoint q.val) := rfl

/-- Read through the global chart, the map of the canonical presentation is
the placement of the attachment in the round ball. -/
theorem canonicalPresentation_materialChart (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image)
    (q : ↥(Attachment.punctured f h X)) :
    (canonicalPresentation m).j.map (materialChart M insideX holes q) = M.ballPoint q.val := by
  rw [canonicalPresentation_map,materialChart_val,Diffeomorph.symm_apply_apply]

/-- The labeled boundary of each hole of the attachment is the frontier of
the hole of the canonical presentation with the same label. -/
theorem canonicalPresentation_holeBoundary (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (refModelHole m).image) (i : Bool) :
    (canonicalPresentation m).j.map '' (materialChart M insideX holes ''
      {q | q.val ∈ Attachment.holeBoundary f h i (X i)}) =
      frontier ((canonicalPresentation m).hole i).image := by
  have b := M.ballPoint_image_holeBoundary (Y:=fun _ => refModelHole m) insideX
    (fun _ => refModelHole_inside) holes i
  change _ = frontier (refPhysicalHole m i).image
  rw [image_image]
  have sub : Attachment.holeBoundary f h i (X i) ⊆ Attachment.punctured f h X := by
    rintro _ ⟨v,hv,rfl⟩
    have vb : v ∈ closedBall (0:V) 1 :=
      ((X i).isClosed_image.frontier_subset.trans ((insideX i).trans ball_subset_closedBall)) hv
    exact (Attachment.tip_mem_punctured_iff insideX vb).mpr
      (fun hin => disjoint_left.mp disjoint_interior_frontier hin hv)
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    change (canonicalPresentation m).j.map (materialChart M insideX holes q) ∈ _
    rw [canonicalPresentation_materialChart M insideX holes]
    exact b ▸ mem_image_of_mem _ hq
  · intro w hw
    have hw' : w ∈ M.ballPoint '' Attachment.holeBoundary f h i (X i) := b ▸ hw
    obtain ⟨q,hq,rfl⟩ := hw'
    exact ⟨⟨q,sub hq⟩,hq,canonicalPresentation_materialChart M insideX holes ⟨q,sub hq⟩⟩

end Chart

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
