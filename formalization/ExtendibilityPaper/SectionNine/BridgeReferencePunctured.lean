import ExtendibilityPaper.SectionNine.BridgeReferencePlacedHoles
import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientMatch

/-! The punctured three-disk attachment in the round ball.

A ball-preserving matching `M` of a three-disk attachment onto the
reference attachment, followed by the three placements of the round
reference, is a homeomorphism `M.ballHomeomorph` of the attachment onto the
closed unit ball. Its ambient value is `M.ballPoint`. On the middle disk it
is the middle matching followed by `packMid`, and on each end it is the end
matching followed by the placement of that end.

Let each end of the source have a smooth hole `X i` strictly inside it, and
let `M` send it onto a smooth hole `Y i` strictly inside the reference end.
The placed hole `placedHole i (Y i)` is a smooth disk strictly inside the
round ball, and the two placed holes are disjoint. Then `M.ballPoint` maps

* the punctured attachment onto the closed unit ball with the interiors of
  the two placed holes removed;
* the labeled boundary of hole `i` onto the frontier of the placed hole `i`;
* the annular piece of end `i` onto the placed end with the interior of its
  hole removed, and the middle disk onto the middle piece.

Its restriction to the punctured attachment is a topological embedding.
These are the body, the holes and the occupied set of a punctured
presentation. No smooth structure on the quotient is used or asserted.

For arbitrary closed attaching diagrams and arbitrary smooth holes such a
matching exists, with the seam formulas of the punctured matching read in
the explicit charts of the reference. -/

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
local notation "P" => ℝ × Ambient m

/-! The reference attachment. -/

/-- The ambient value of the reference homeomorphism. -/
def refPoint (m : ℕ) (q : Attachment (refMiddle m) (refEnd m)) : Ambient (m+1) :=
  (refHomeomorph m q).val

theorem refPoint_injective : Injective (refPoint m) :=
  Subtype.val_injective.comp (refHomeomorph m).injective

theorem refPoint_mem (q : Attachment (refMiddle m) (refEnd m)) :
    refPoint m q ∈ closedBall (0:V) 1 := (refHomeomorph m q).property

theorem refPoint_image_tip (i : Bool) {W : Set V} (sub : W ⊆ closedBall (0:V) 1) :
    refPoint m '' (Attachment.tip (refMiddle m) (refEnd m) i '' W) = refEndPack m i '' W := by
  rw [image_image]
  exact image_congr fun v hv => refHomeomorph_tip i (sub hv)

theorem refPoint_image_middle {W : Set V} (sub : W ⊆ closedBall (0:V) 1) :
    refPoint m '' (Attachment.middle (refMiddle m) (refEnd m) '' W) =
      packMid (refPole m : V) '' W := by
  rw [image_image]
  exact image_congr fun v hv => refHomeomorph_middle (sub hv)

/-- The punctured reference attachment is placed onto the round ball with
the interiors of the two placed holes removed. -/
theorem refPoint_image_punctured (Y : Bool → SmoothDiskEmbedding (m+1))
    (inside : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    refPoint m '' Attachment.punctured (refMiddle m) (refEnd m) Y =
      closedBall (0:V) 1 \ (interior (placedHole false (Y false) (inside false)).image ∪
        interior (placedHole true (Y true) (inside true)).image) := by
  have sub (i : Bool) : interior (Y i).image ⊆ closedBall (0:V) 1 :=
    interior_subset.trans ((inside i).trans ball_subset_closedBall)
  have hit (i : Bool) {v : V} (hv : v ∈ interior (Y i).image)
      {q : Attachment (refMiddle m) (refEnd m)} (e : refEndPack m i v = refPoint m q) :
      q ∈ Attachment.hole (refMiddle m) (refEnd m) i (Y i) := by
    have : refPoint m (Attachment.tip (refMiddle m) (refEnd m) i v) = refPoint m q :=
      (refHomeomorph_tip i (sub i hv)).trans e
    exact ⟨v,hv,refPoint_injective this⟩
  rw [placedHole_interior,placedHole_interior]
  ext w
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨refPoint_mem q,?_⟩
    rintro (⟨v,hv,e⟩ | ⟨v,hv,e⟩)
    · exact hq false (hit false hv e)
    · exact hq true (hit true hv e)
  · rintro ⟨hw,out⟩
    refine ⟨(refHomeomorph m).symm ⟨w,hw⟩,?_,?_⟩
    · rintro i ⟨v,hv,e⟩
      have val : refEndPack m i v = w := by
        have := congrArg (refPoint m) e
        rw [refPoint,refHomeomorph_tip i (sub i hv)] at this
        rw [this,refPoint,Homeomorph.apply_symm_apply]
      apply out
      cases i
      · exact Or.inl ⟨v,hv,val⟩
      · exact Or.inr ⟨v,hv,val⟩
    · rw [refPoint,Homeomorph.apply_symm_apply]

/-! The placement of a matched attachment. -/

/-- A matching onto the reference followed by the reference homeomorphism:
a homeomorphism of the attachment onto the closed unit ball. -/
def BallMatch.ballHomeomorph {f h : Bool → RoundBall.Source m → S}
    (M : BallMatch f (refMiddle m) h (refEnd m)) : Attachment f h ≃ₜ RoundBall.Source (m+1) :=
  M.homeomorph.trans (refHomeomorph m)

/-- The ambient value of `ballHomeomorph`. -/
def BallMatch.ballPoint {f h : Bool → RoundBall.Source m → S}
    (M : BallMatch f (refMiddle m) h (refEnd m)) (q : Attachment f h) : V :=
  (M.ballHomeomorph q).val

section Match
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
  (M : BallMatch f (refMiddle m) h (refEnd m))

theorem BallMatch.ballPoint_eq (q : Attachment f h) :
    M.ballPoint q = refPoint m (M.homeomorph q) := rfl

theorem BallMatch.ballPoint_injective : Injective M.ballPoint :=
  Subtype.val_injective.comp M.ballHomeomorph.injective

theorem BallMatch.isEmbedding_ballPoint : IsEmbedding M.ballPoint :=
  IsEmbedding.subtypeVal.comp M.ballHomeomorph.isEmbedding

theorem BallMatch.ballPoint_mem (q : Attachment f h) : M.ballPoint q ∈ closedBall (0:V) 1 :=
  (M.ballHomeomorph q).property

theorem BallMatch.range_ballPoint : range M.ballPoint = closedBall (0:V) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    exact M.ballPoint_mem q
  · intro w hw
    exact ⟨M.ballHomeomorph.symm ⟨w,hw⟩,by
      rw [BallMatch.ballPoint,Homeomorph.apply_symm_apply]⟩

/-- On the middle disk the placement is the middle matching followed by
the middle placement. -/
theorem BallMatch.ballPoint_middle {v : V} (hv : v ∈ closedBall (0:V) 1) :
    M.ballPoint (Attachment.middle f h v) = packMid (refPole m : V) (M.A v) := by
  rw [M.ballPoint_eq,M.homeomorph_middle hv]
  exact refHomeomorph_middle (M.mapsA v hv)

/-- On each end the placement is the end matching followed by the
placement of that end. -/
theorem BallMatch.ballPoint_tip (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    M.ballPoint (Attachment.tip f h i v) = refEndPack m i (M.C i v) := by
  rw [M.ballPoint_eq,M.homeomorph_tip i hv]
  exact refHomeomorph_tip i (M.mapsC i v hv)

theorem BallMatch.ballPoint_image (s : Set (Attachment f h)) :
    M.ballPoint '' s = refPoint m '' (M.homeomorph '' s) :=
  (image_image (refPoint m) M.homeomorph s).symm

/-- The middle disk is placed onto the middle piece of the round ball. -/
theorem BallMatch.ballPoint_image_middle :
    M.ballPoint '' (Attachment.middle f h '' closedBall (0:V) 1) = mid (refPole m : V) := by
  rw [←(packMid_bijOn (norm_refPole (m:=m))).image_eq]
  conv_rhs => rw [←M.ballA]
  rw [image_image,image_image]
  exact image_congr fun v hv => M.ballPoint_middle hv

variable {X Y : Bool → SmoothDiskEmbedding (m+1)}

/-- The punctured attachment is placed onto the round ball with the
interiors of the two placed holes removed. -/
theorem BallMatch.ballPoint_image_punctured (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) :
    M.ballPoint '' Attachment.punctured f h X =
      closedBall (0:V) 1 \ (interior (placedHole false (Y false) (insideY false)).image ∪
        interior (placedHole true (Y true) (insideY true)).image) := by
  rw [M.ballPoint_image,M.image_punctured insideX holes,refPoint_image_punctured Y insideY]

/-- The labeled boundary of each hole is placed onto the frontier of the
placed hole with the same label. -/
theorem BallMatch.ballPoint_image_holeBoundary (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (i : Bool) :
    M.ballPoint '' Attachment.holeBoundary f h i (X i) =
      frontier (placedHole i (Y i) (insideY i)).image := by
  rw [M.ballPoint_image,M.image_holeBoundary insideX holes i,placedHole_frontier]
  exact refPoint_image_tip i ((Y i).isClosed_image.frontier_subset.trans
    ((insideY i).trans ball_subset_closedBall))

/-- The annular piece of each end is placed onto the placed end with the
interior of its placed hole removed. -/
theorem BallMatch.ballPoint_image_annulus (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) (i : Bool) :
    M.ballPoint '' Attachment.annulus f h i (X i) =
      refEndPack m i '' closedBall (0:V) 1 \ interior (placedHole i (Y i) (insideY i)).image := by
  have sub : interior (Y i).image ⊆ closedBall (0:V) 1 :=
    interior_subset.trans ((insideY i).trans ball_subset_closedBall)
  rw [M.ballPoint_image,M.image_annulus holes i,placedHole_interior]
  unfold Attachment.annulus
  rw [refPoint_image_tip i Set.sdiff_subset]
  ext w
  constructor
  · rintro ⟨v,⟨hv,out⟩,rfl⟩
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro ⟨v',hv',e⟩
    exact out (refEndPack_injOn i (sub hv') hv e ▸ hv')
  · rintro ⟨⟨v,hv,rfl⟩,out⟩
    exact ⟨v,⟨hv,fun hin => out ⟨v,hin,rfl⟩⟩,rfl⟩

/-- The restriction of the placement to the punctured attachment. -/
def BallMatch.puncturedPoint (M : BallMatch f (refMiddle m) h (refEnd m))
    (X : Bool → SmoothDiskEmbedding (m+1)) (q : ↥(Attachment.punctured f h X)) : V :=
  M.ballPoint q.val

theorem BallMatch.puncturedPoint_injective : Injective (M.puncturedPoint X) :=
  M.ballPoint_injective.comp Subtype.val_injective

/-- The punctured attachment is topologically embedded in the ambient
space. -/
theorem BallMatch.isEmbedding_puncturedPoint : IsEmbedding (M.puncturedPoint X) :=
  M.isEmbedding_ballPoint.comp IsEmbedding.subtypeVal

/-- The occupied set of the punctured attachment: the round ball, as the
standard round disk, with the interiors of the two placed holes removed. -/
theorem BallMatch.range_puncturedPoint (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1)
    (holes : ∀ i, M.C i '' (X i).image = (Y i).image) :
    range (M.puncturedPoint X) = (SmoothDiskEmbedding.round (0:V) 1 one_pos).image \
      (interior (placedHole false (Y false) (insideY false)).image ∪
        interior (placedHole true (Y true) (insideY true)).image) := by
  rw [SmoothDiskEmbedding.round_image,←M.ballPoint_image_punctured insideX insideY holes]
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,q.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,rfl⟩

end Match

/-- Each placed hole lies in the interior of the round body. -/
theorem placedHole_subset_interior_round (i : Bool) (D : SmoothDiskEmbedding (m+1))
    (inside : D.image ⊆ ball (0:V) 1) :
    (placedHole i D inside).image ⊆
      interior (SmoothDiskEmbedding.round (0:V) 1 one_pos).image := by
  rw [SmoothDiskEmbedding.round_image,interior_closedBall _ one_ne_zero]
  exact placedHole_inside i D inside

/-- The placed hole lies in its own placed end. -/
theorem placedHole_subset_end (i : Bool) (D : SmoothDiskEmbedding (m+1))
    (inside : D.image ⊆ ball (0:V) 1) :
    (placedHole i D inside).image ⊆ refEndPack m i '' closedBall (0:V) 1 := by
  rw [placedHole_image]
  exact image_mono (inside.trans ball_subset_closedBall)

/-! Arbitrary diagrams and holes. -/

variable [NeZero m]

/-- Arbitrary closed attaching diagrams, an arbitrary smooth hole strictly
inside each end, and an arbitrary smooth model hole strictly inside each end
of the reference. There are open face charts `Fc`, `Hc` extending the
attaching maps and a ball-preserving matching `M` onto the reference such
that the placement `M.ballPoint` maps the punctured attachment onto the round
ball with the interiors of the two placed model holes removed, each labeled
hole boundary onto the frontier of its placed hole, each annular piece onto
its placed end without the interior of its hole, and the middle disk onto the
middle piece. Past the rims, at radius at least `1 - δ`, the matching is the
radial product of the turn of the face parameter, with the explicit charts
of the reference on the target side. -/
theorem punctured_attachment_round_ball (f h : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,h], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (Fc Hc : Bool → E → S) (ε δ : ℝ) (M : BallMatch f (refMiddle m) h (refEnd m)),
      0 < ε ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ i (x : RoundBall.Source m), Fc i x.val = f i x ∧ Hc i x.val = h i x) ∧
      (∀ i, ∃ U, OpenFaceChartOn (Fc i) U) ∧ (∀ i, ∃ U, OpenFaceChartOn (Hc i) U) ∧
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, (X i).image ⊆ ball (0:V) (1-δ) ∧ (Y i).image ⊆ ball (0:V) (1-δ)) ∧
      (∀ i, M.C i '' (X i).image = (Y i).image) ∧
      M.ballPoint '' Attachment.punctured f h X =
        closedBall (0:V) 1 \ (interior (placedHole false (Y false) (insideY false)).image ∪
          interior (placedHole true (Y true) (insideY true)).image) ∧
      (∀ i, M.ballPoint '' Attachment.holeBoundary f h i (X i) =
        frontier (placedHole i (Y i) (insideY i)).image) ∧
      (∀ i, M.ballPoint '' Attachment.annulus f h i (X i) =
        refEndPack m i '' closedBall (0:V) 1 \
          interior (placedHole i (Y i) (insideY i)).image) ∧
      M.ballPoint '' (Attachment.middle f h '' closedBall (0:V) 1) = mid (refPole m : V) ∧
      (∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.middle f h v) = packMid (refPole m : V) (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.tip f h i v) = refEndPack m i (M.C i v)) ∧
      (∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 1-δ ≤ r →
        M.A (r • (Fc i x).val) = r • (refMiddleChart m i (M.O i x)).val ∧
        M.C i (r • (Hc i x).val) = r • (refEndChart m i (M.O i x)).val) ∧
      ∀ i (q : P), q.2 ∈ closedBall (0:E) (1+ε) →
        (-δ ≤ q.1 → q.1 ≤ 0 →
          M.ballPoint (Attachment.middle f h (innerCollar (Fc i) q)) =
            packMid (refPole m : V)
              (innerCollar (refMiddleChart m i) (seamTurn (M.O i) q))) ∧
        (0 ≤ q.1 → q.1 ≤ δ →
          M.ballPoint (Attachment.tip f h i (outerCollar (Hc i) q)) =
            refEndPack m i (outerCollar (refEndChart m i) (seamTurn (M.O i) q))) := by
  choose Fc _ cF extF using fun i => exists_open_face_chart (f i)
    (smooth f (by simp) i) (inj f (by simp) i) (reg f (by simp) i)
  choose Hc _ cH extH using fun i => exists_open_face_chart (h i)
    (smooth h (by simp) i) (inj h (by simp) i) (reg h (by simp) i)
  have ext : ∀ i (x : RoundBall.Source m), Fc i x.val = f i x ∧
      refMiddleChart m i x.val = refMiddle m i x ∧ Hc i x.val = h i x ∧
      refEndChart m i x.val = refEnd m i x :=
    fun i x => ⟨extF i x,rfl,extH i x,rfl⟩
  have charts : ∀ u ∈ [Fc,refMiddleChart m,Hc,refEndChart m], ∀ i,
      ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_,cF i⟩
    · exact refMiddleChart_openFaceChart i
    · exact ⟨_,cH i⟩
    · exact refEndChart_openFaceChart i
  obtain ⟨ε,δ,M,hε,hδ,δle,normA,small,holes,-,-,-,-,-,radial,seam⟩ :=
    punctured_attachment_homeomorph_of_open_charts f (refMiddle m) h (refEnd m) Fc
      (refMiddleChart m) Hc (refEndChart m) ext charts apartf refMiddle_disjoint X Y
      insideX insideY
  refine ⟨Fc,Hc,ε,δ,M,hε,hδ,δle,fun i x => ⟨extF i x,extH i x⟩,fun i => ⟨_,cF i⟩,
    fun i => ⟨_,cH i⟩,normA,small,holes,M.ballPoint_image_punctured insideX insideY holes,
    M.ballPoint_image_holeBoundary insideX insideY holes,
    M.ballPoint_image_annulus insideY holes,M.ballPoint_image_middle,
    fun v hv => M.ballPoint_middle hv,fun i v hv => M.ballPoint_tip i hv,radial,?_⟩
  intro i q hq
  constructor
  · intro lo hi
    rw [M.ballPoint_eq,(seam i q hq).1 lo hi]
    apply refHomeomorph_middle
    rw [mem_closedBall_zero_iff,norm_innerCollar _ (show -1 ≤ (seamTurn (M.O i) q).1 by
      change -1 ≤ q.1; linarith)]
    change 1+q.1 ≤ 1
    linarith
  · intro lo hi
    rw [M.ballPoint_eq,(seam i q hq).2 lo hi]
    apply refHomeomorph_tip
    rw [mem_closedBall_zero_iff,norm_outerCollar _ (show (seamTurn (M.O i) q).1 ≤ 1 by
      change q.1 ≤ 1; linarith)]
    change 1-q.1 ≤ 1
    linarith

/-- The round model hole of radius one half in an end of the reference. -/
def refModelHole (m : ℕ) [NeZero m] : SmoothDiskEmbedding (m+1) :=
  SmoothDiskEmbedding.round (0:Ambient (m+1)) (1/2) (by norm_num)

theorem refModelHole_inside : (refModelHole m).image ⊆ ball (0:V) 1 := by
  rw [refModelHole,SmoothDiskEmbedding.round_image]
  exact closedBall_subset_ball (by norm_num)

/-- The physical hole of end `i` for the round model holes: the placed
closed ball of radius one half. It does not depend on the attachment. -/
def refPhysicalHole (m : ℕ) [NeZero m] (i : Bool) : SmoothDiskEmbedding (m+1) :=
  placedHole i (refModelHole m) refModelHole_inside

theorem refPhysicalHole_image (i : Bool) :
    (refPhysicalHole m i).image = refEndPack m i '' closedBall (0:V) (1/2) := by
  rw [refPhysicalHole,placedHole_image,refModelHole,SmoothDiskEmbedding.round_image]

theorem refPhysicalHole_inside (i : Bool) :
    (refPhysicalHole m i).image ⊆
      interior (SmoothDiskEmbedding.round (0:V) 1 one_pos).image :=
  placedHole_subset_interior_round i _ _

theorem refPhysicalHole_apart :
    Disjoint (refPhysicalHole m false).image (refPhysicalHole m true).image :=
  placedHoles_disjoint (fun _ => refModelHole m) (fun _ => refModelHole_inside)

/-- Arbitrary closed attaching diagrams and arbitrary smooth holes strictly
inside the ends. The punctured attachment is topologically embedded in the
ambient space with image the round unit ball without the interiors of the
two fixed physical holes `refPhysicalHole m i`, which are disjoint smooth
disks strictly inside the ball. Each labeled hole boundary is mapped onto
the frontier of the physical hole with the same label. -/
theorem punctured_attachment_presentation (f h : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,h], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (X : Bool → SmoothDiskEmbedding (m+1)) (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    ∃ M : BallMatch f (refMiddle m) h (refEnd m),
      (∀ x, ‖M.A x‖ = ‖x‖) ∧
      (∀ i, M.C i '' (X i).image = closedBall (0:V) (1/2)) ∧
      IsEmbedding (M.puncturedPoint X) ∧
      range (M.puncturedPoint X) = (SmoothDiskEmbedding.round (0:V) 1 one_pos).image \
        (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image) ∧
      (∀ i, M.ballPoint '' Attachment.holeBoundary f h i (X i) =
        frontier (refPhysicalHole m i).image) ∧
      (∀ i, M.ballPoint '' Attachment.annulus f h i (X i) =
        refEndPack m i '' closedBall (0:V) 1 \ interior (refPhysicalHole m i).image) ∧
      M.ballPoint '' (Attachment.middle f h '' closedBall (0:V) 1) = mid (refPole m : V) ∧
      (∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.middle f h v) = packMid (refPole m : V) (M.A v)) ∧
      ∀ i, ∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.tip f h i v) = refEndPack m i (M.C i v) := by
  obtain ⟨-,-,-,-,M,-,-,-,-,-,-,normA,-,holes,-,bdy,ann,midp,mid,tip,-,-⟩ :=
    punctured_attachment_round_ball f h smooth inj reg apartf X (fun _ => refModelHole m)
      insideX (fun _ => refModelHole_inside)
  refine ⟨M,normA,fun i => ?_,M.isEmbedding_puncturedPoint,
    M.range_puncturedPoint insideX (fun _ => refModelHole_inside) holes,bdy,ann,midp,mid,tip⟩
  rw [holes i,refModelHole,SmoothDiskEmbedding.round_image]

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.refPoint_image_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.ballHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.range_puncturedPoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_round_ball,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.punctured_attachment_presentation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
