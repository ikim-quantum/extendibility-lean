import ExtendibilityPaper.SectionNine.BridgeNearMiddleCollar
import ExtendibilityPaper.SectionNine.BridgeReferencePunctured
import ExtendibilityPaper.SectionNine.BridgeReferenceRimComparisons

/-! The corrected placement of the reference three-disk attachment.

The near face correction `J` of `exists_near_middle_collar_correction` maps
the closed unit ball onto itself and fixes the unit sphere pointwise. So `J`
on the middle disk and the identity on both ends is a `BallMatch` of the
reference attachment with itself, with no turn of the face parameters.
Followed by the reference homeomorphism it is a homeomorphism of the
reference attachment onto the closed unit ball. Its ambient value `point` is

* `packMid ∘ J` on the middle disk;
* `refEndPack i` on the end `i`, as before the correction.

On the near sheet of the middle disk the corrected placement is the single
fold. For `q = (t,x)` with `0 ≤ t` in an open neighborhood of the whole
closed face `{0} × closedBall 0 1`, rim included, let

  `w = (1 - t) • backChart x`,
  `v = point (middle ((1 - t) • nearChart x))`.

Then `v` is in the middle piece and `fold pole v = w`. On the near end the
uncorrected placement `v' = point (tip false w)` has
`fold pole (mirror pole v') = w` for every `w` of the ball. So both sheets
of the near cut are read by the fold of the physical half balls in the same
raw collar coordinate `w`, and both are calibrated sheet readings
`SheetReads` of `w` at the physical point itself.

The far face is not changed: on an open neighborhood of the back hemisphere
the corrected placement of the middle disk is `packMid`. There both sheets
are calibrated sheet readings of `w` at the point `sigma (fold ·)` of the
physical point, the coordinate of `far_face_chart`.

Both ends are placed as before. So the holes, their boundaries, the annular
pieces and the punctured attachment have the same images as under the
uncorrected reference placement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim

/-! ### The single fold and the readings, for an arbitrary axis -/

section Axis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {p : X}

/-- The middle placement of the transition of `w` is the point of the middle
piece whose fold is `w`, when the inversion of `w` is on the side of the
axis. -/
theorem fold_packMid_transition (hp : ‖p‖=1) {w : X} (hw : ‖w‖ ≤ 1)
    (pos : 0 ≤ ⟪p,sigma p w⟫_ℝ) :
    packMid p (transition p w) ∈ mid p ∧ fold p (packMid p (transition p w)) = w := by
  obtain ⟨u,hu,rfl⟩ := (fold_bijOn hp).surjOn (mem_closedBall_zero_iff.mpr hw)
  have hmid : u ∈ mid p := ⟨hu,pos⟩
  have back : packMid p (transition p (fold p u)) = u := (packMid_invOn hp).1 hmid
  rw [back]
  exact ⟨hmid,rfl⟩

/-- The inversion of `w` is strictly on the side of the axis. For `w` in the
ball this is the positivity of the numerator of `inner_sigma`. -/
def nearMargin (p : X) : Set X := {w | 0 < 2*‖w‖^2-5*⟪p,w⟫_ℝ+2}

theorem isOpen_nearMargin : IsOpen (nearMargin p) :=
  isOpen_lt continuous_const
    (((continuous_const.mul (continuous_norm.pow 2)).sub
      (continuous_const.mul (continuous_const.inner continuous_id))).add continuous_const)

theorem backHemisphere_subset_nearMargin : backHemisphere p ⊆ nearMargin p := by
  intro w hw
  change 0 < 2*‖w‖^2-5*⟪p,w⟫_ℝ+2
  rw [hw.1]
  linarith [hw.2]

theorem inner_sigma_pos_of_nearMargin (hp : ‖p‖=1) {w : X} (hw : ‖w‖ ≤ 1)
    (mem : w ∈ nearMargin p) : 0 < ⟪p,sigma p w⟫_ℝ := by
  rw [inner_sigma hp hw]
  exact div_pos mem (by linarith [one_le_sub_two hp hw])

/-- A point of the half ball of the axis is a calibrated reading of its
fold on the sheet of the middle disk. -/
theorem sheetReads_fold (hp : ‖p‖=1) {v : X} (hv : v ∈ halfBall p) :
    SheetReads hp true (fold p v) v := by
  obtain ⟨z,hs,ht,h,_⟩ := folded_reference_rim_coordinates hp hv
  exact ⟨z,hs,ht,h⟩

/-- A point of the near end is a calibrated reading of its unfolding on the
sheet of the end. -/
theorem sheetReads_unfoldEnd0 (hp : ‖p‖=1) {v : X} (hv : v ∈ end0 p) :
    SheetReads hp false (unfoldEnd0 p v) v := by
  obtain ⟨z,hs,ht,_,h⟩ := folded_reference_rim_coordinates hp ((mirror_bijOn hp).mapsTo hv)
  rw [physicalChart_mirror hp,mirror_mirror hp] at h
  exact ⟨z,hs,ht,h⟩

/-- At the far cut the middle placement of `w` is a calibrated reading of
`w` in the coordinate `sigma ∘ fold` of the far face. -/
theorem sheetReads_far_middle (hp : ‖p‖=1) {w : X} (hw : w ∈ closedBall (0:X) 1) :
    SheetReads hp true w (sigma p (fold p (packMid p w))) := by
  have hu := (packMid_bijOn hp).mapsTo hw
  have r := sheetReads_fold hp
    (show sigma p (fold p (packMid p w)) ∈ halfBall p from ⟨norm_sigma_fold_le hp hu.1,hu.2⟩)
  have eq : fold p (sigma p (fold p (packMid p w))) = w := (packMid_invOn hp).2 hw
  rwa [eq] at r

/-- At the far cut the placement of the far end is a calibrated reading in
the same coordinate. -/
theorem sheetReads_far_tip (hp : ‖p‖=1) {w : X} (hw : w ∈ closedBall (0:X) 1) :
    SheetReads hp false w (sigma p (fold p (packEnd1 p w))) := by
  have hu := (packEnd1_bijOn hp).mapsTo hw
  have r := sheetReads_unfoldEnd0 hp
    (show sigma p (fold p (packEnd1 p w)) ∈ end0 p from ⟨norm_sigma_fold_le hp hu.1,hu.2⟩)
  have eq : unfoldEnd0 p (sigma p (fold p (packEnd1 p w))) = w := (packEnd1_invOn hp).2 hw
  rwa [eq] at r

end Axis

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-! ### The correction -/

/-- A correction of the transverse coordinate of the middle disk at the near
face of the reference: the data of `exists_near_middle_collar_correction`. -/
structure NearCorrection (m : ℕ) where
  J : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)
  O : Set (Ambient (m+1))
  W : Set (ℝ × Ambient m)
  ball : J '' closedBall (0:Ambient (m+1)) 1 = closedBall (0:Ambient (m+1)) 1
  sphere : ∀ z : Ambient (m+1), ‖z‖ = 1 → J z = z
  isOpen_O : IsOpen O
  back : backHemisphere (refPole m : Ambient (m+1)) ⊆ O
  fixed : ∀ z ∈ O, J z = z
  isOpen_W : IsOpen W
  face : ({0} : Set ℝ) ×ˢ closedBall (0:Ambient m) 1 ⊆ W
  collar : ∀ q ∈ W, |q.1| < 1 ∧ q.2 ∈ nearDomain m ∧
    J (outerCollar (nearChart m) q) =
      transition (refPole m : Ambient (m+1)) (outerCollar (backChart m) q)

/-- A correction exists. Nothing is assumed. -/
theorem nonempty_nearCorrection : Nonempty (NearCorrection m) := by
  obtain ⟨J,O,W,ball,sphere,hO,back,fixed,hW,face,collar⟩ :=
    exists_near_middle_collar_correction (m:=m)
  exact ⟨⟨J,O,W,ball,sphere,hO,back,fixed,hW,face,collar⟩⟩

theorem continuous_outerCollar_backChart :
    Continuous fun q : P => outerCollar (backChart m) q := by
  have val : Continuous fun x : E => (backChart m x : V) :=
    continuousOn_univ.mp (backChart_openFaceChart (m:=m)).contDiffOn_val.continuousOn
  change Continuous fun q : P => (1-q.1) • (backChart m q.2 : V)
  exact (continuous_const.sub continuous_fst).smul (val.comp continuous_snd)

/-- The parameters of the near sheet on which the corrected placement is the
single fold: the neighborhood of the correction, with the inversion of the
raw collar point strictly on the side of the axis. -/
def NearCorrection.nearSheet (K : NearCorrection m) : Set (ℝ × Ambient m) :=
  K.W ∩ (fun q => outerCollar (backChart m) q) ⁻¹' nearMargin (refPole m : Ambient (m+1))

theorem NearCorrection.isOpen_nearSheet (K : NearCorrection m) : IsOpen K.nearSheet :=
  K.isOpen_W.inter (isOpen_nearMargin.preimage continuous_outerCollar_backChart)

/-- The near sheet neighborhood contains the whole closed face, rim
included. -/
theorem NearCorrection.face_subset_nearSheet (K : NearCorrection m) :
    ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ K.nearSheet := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have t0 : t = 0 := mem_singleton_iff.mp ht
  subst t
  refine ⟨K.face ⟨rfl,hx⟩,?_⟩
  change outerCollar (backChart m) (0,x) ∈ nearMargin (refPole m : V)
  rw [outerCollar_zero]
  exact backHemisphere_subset_nearMargin (backChart_mem hx)

/-- The parameters of the far sheet of the middle disk on which the
correction does nothing. -/
def NearCorrection.farSheet (K : NearCorrection m) : Set (ℝ × Ambient m) :=
  (fun q => outerCollar (backChart m) q) ⁻¹' K.O

theorem NearCorrection.isOpen_farSheet (K : NearCorrection m) : IsOpen K.farSheet :=
  K.isOpen_O.preimage continuous_outerCollar_backChart

theorem NearCorrection.face_subset_farSheet (K : NearCorrection m) :
    ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ K.farSheet := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have t0 : t = 0 := mem_singleton_iff.mp ht
  subst t
  change outerCollar (backChart m) (0,x) ∈ K.O
  rw [outerCollar_zero]
  exact K.back (backChart_mem hx)

theorem outerCollar_mem_closedBall (F : E → S) {q : P} (h0 : 0 ≤ q.1) (h1 : q.1 ≤ 1) :
    outerCollar F q ∈ closedBall (0:V) 1 := by
  rw [mem_closedBall_zero_iff,norm_outerCollar F h1]
  linarith


theorem faceParameter_refl (x : RoundBall.Source m) :
    faceParameter (LinearIsometryEquiv.refl ℝ (Ambient m)) x = x := Subtype.ext rfl

/-! ### The self-map of the reference attachment and the corrected placement -/

/-- The correction on the middle disk and the identity on both ends: a
ball-preserving matching of the reference attachment with itself, with no
turn of the face parameters. -/
def NearCorrection.toBallMatch (K : NearCorrection m) :
    BallMatch (refMiddle m) (refMiddle m) (refEnd m) (refEnd m) where
  A := K.J
  C _ := Diffeomorph.refl _ _ _
  O _ := LinearIsometryEquiv.refl ℝ (Ambient m)
  ballA := K.ball
  ballC _ := image_id _
  placeA i x := by
    rw [faceParameter_refl]
    exact K.sphere _ (mem_sphere_zero_iff_norm.mp (refMiddle m i x).property)
  placeC i x := by
    rw [faceParameter_refl]
    rfl

theorem NearCorrection.toBallMatch_A (K : NearCorrection m) (v : V) :
    K.toBallMatch.A v = K.J v := rfl

theorem NearCorrection.toBallMatch_C (K : NearCorrection m) (i : Bool) (v : V) :
    K.toBallMatch.C i v = v := rfl

/-- The self-map of the reference attachment is the identity on both
ends. -/
theorem NearCorrection.homeomorph_tip (K : NearCorrection m) (i : Bool) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    K.toBallMatch.homeomorph (Attachment.tip (refMiddle m) (refEnd m) i v) =
      Attachment.tip (refMiddle m) (refEnd m) i v :=
  K.toBallMatch.homeomorph_tip i hv

/-- On the middle disk it is the correction. -/
theorem NearCorrection.homeomorph_middle (K : NearCorrection m) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    K.toBallMatch.homeomorph (Attachment.middle (refMiddle m) (refEnd m) v) =
      Attachment.middle (refMiddle m) (refEnd m) (K.J v) :=
  K.toBallMatch.homeomorph_middle hv

/-- The corrected placement: a homeomorphism of the reference attachment
onto the closed unit ball. -/
def NearCorrection.ballHomeomorph (K : NearCorrection m) :
    Attachment (refMiddle m) (refEnd m) ≃ₜ RoundBall.Source (m+1) :=
  K.toBallMatch.ballHomeomorph

/-- The ambient value of the corrected placement. -/
def NearCorrection.point (K : NearCorrection m) (q : Attachment (refMiddle m) (refEnd m)) :
    Ambient (m+1) :=
  K.toBallMatch.ballPoint q

theorem NearCorrection.point_eq (K : NearCorrection m)
    (q : Attachment (refMiddle m) (refEnd m)) :
    K.point q = refPoint m (K.toBallMatch.homeomorph q) := rfl

theorem NearCorrection.point_eq_ballHomeomorph (K : NearCorrection m)
    (q : Attachment (refMiddle m) (refEnd m)) : K.point q = (K.ballHomeomorph q).val := rfl

/-- The corrected placement of the middle disk is `packMid ∘ J`. -/
theorem NearCorrection.point_middle (K : NearCorrection m) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    K.point (Attachment.middle (refMiddle m) (refEnd m) v) =
      packMid (refPole m : V) (K.J v) :=
  K.toBallMatch.ballPoint_middle hv

/-- Both ends are placed as before the correction. -/
theorem NearCorrection.point_tip (K : NearCorrection m) (i : Bool) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    K.point (Attachment.tip (refMiddle m) (refEnd m) i v) = refEndPack m i v :=
  K.toBallMatch.ballPoint_tip i hv

theorem NearCorrection.point_tip_eq_refPoint (K : NearCorrection m) (i : Bool) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    K.point (Attachment.tip (refMiddle m) (refEnd m) i v) =
      refPoint m (Attachment.tip (refMiddle m) (refEnd m) i v) :=
  (K.point_tip i hv).trans (refHomeomorph_tip i hv).symm

/-- On the neighborhood `O` of the back hemisphere the middle disk is placed
as before the correction. -/
theorem NearCorrection.point_middle_of_mem (K : NearCorrection m) {v : V}
    (hv : v ∈ closedBall (0:V) 1) (hO : v ∈ K.O) :
    K.point (Attachment.middle (refMiddle m) (refEnd m) v) = packMid (refPole m : V) v := by
  rw [K.point_middle hv,K.fixed v hO]

/-! ### The near cut -/

/-- On the near sheet the corrected placement is the middle placement of the
transition of the raw collar point. -/
theorem NearCorrection.point_near (K : NearCorrection m) {q : P} (hq : q ∈ K.nearSheet)
    (h0 : 0 ≤ q.1) :
    K.point (Attachment.middle (refMiddle m) (refEnd m) (outerCollar (nearChart m) q)) =
      packMid (refPole m : V) (transition (refPole m : V) (outerCollar (backChart m) q)) := by
  have c := K.collar q hq.1
  rw [K.point_middle (outerCollar_mem_closedBall _ h0 (abs_lt.mp c.1).2.le),c.2.2]

/-- The corrected placement of the near sheet of the middle disk is the
single fold: the placed point is in the middle piece and its fold is the
raw collar point of the back label. This holds on an open neighborhood of
the whole closed face, rim included, at all levels `0 ≤ t`. -/
theorem NearCorrection.fold_point_near (K : NearCorrection m) {q : P} (hq : q ∈ K.nearSheet)
    (h0 : 0 ≤ q.1) :
    K.point (Attachment.middle (refMiddle m) (refEnd m) (outerCollar (nearChart m) q)) ∈
        mid (refPole m : V) ∧
      fold (refPole m : V)
        (K.point (Attachment.middle (refMiddle m) (refEnd m) (outerCollar (nearChart m) q))) =
          outerCollar (backChart m) q := by
  have c := K.collar q hq.1
  have nw : ‖outerCollar (backChart m) q‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (outerCollar_mem_closedBall _ h0 (abs_lt.mp c.1).2.le)
  rw [K.point_near hq h0]
  exact fold_packMid_transition norm_refPole nw
    (inner_sigma_pos_of_nearMargin norm_refPole nw hq.2).le

/-- The placement of the near end is the fold of the mirror image: the
placed point is in the near end and its unfolding is the given point. -/
theorem NearCorrection.unfold_point_tip_near (K : NearCorrection m) {w : V}
    (hw : w ∈ closedBall (0:V) 1) :
    K.point (Attachment.tip (refMiddle m) (refEnd m) false w) ∈ end0 (refPole m : V) ∧
      fold (refPole m : V) (mirror (refPole m : V)
        (K.point (Attachment.tip (refMiddle m) (refEnd m) false w))) = w := by
  rw [K.point_tip false hw]
  exact ⟨(packEnd0_bijOn norm_refPole).mapsTo hw,(packEnd0_invOn norm_refPole).2 hw⟩

/-- The middle sheet at the near cut is a calibrated reading of the raw
collar point, at the placed point itself. -/
theorem NearCorrection.sheetReads_near_middle (K : NearCorrection m) {q : P}
    (hq : q ∈ K.nearSheet) (h0 : 0 ≤ q.1) :
    SheetReads (norm_refPole (m:=m)) true (outerCollar (backChart m) q)
      (K.point (Attachment.middle (refMiddle m) (refEnd m) (outerCollar (nearChart m) q))) := by
  obtain ⟨hmid,eq⟩ := K.fold_point_near hq h0
  have r := sheetReads_fold (norm_refPole (m:=m)) hmid.1
  rwa [eq] at r

/-- The end sheet at the near cut is a calibrated reading of the same raw
collar point, at the placed point itself. -/
theorem NearCorrection.sheetReads_near_tip (K : NearCorrection m) {w : V}
    (hw : w ∈ closedBall (0:V) 1) :
    SheetReads (norm_refPole (m:=m)) false w
      (K.point (Attachment.tip (refMiddle m) (refEnd m) false w)) := by
  obtain ⟨hend,eq⟩ := K.unfold_point_tip_near hw
  have r := sheetReads_unfoldEnd0 (norm_refPole (m:=m)) hend
  rwa [show unfoldEnd0 (refPole m : V)
    (K.point (Attachment.tip (refMiddle m) (refEnd m) false w)) = w from eq] at r

/-! ### The far cut -/

/-- On the far sheet of the middle disk the placement is not changed, on an
open neighborhood of the whole closed far face at all levels `0 ≤ t`. -/
theorem NearCorrection.point_far (K : NearCorrection m) {q : P} (hq : q ∈ K.farSheet)
    (h0 : 0 ≤ q.1) (h1 : q.1 ≤ 1) :
    K.point (Attachment.middle (refMiddle m) (refEnd m) (outerCollar (backChart m) q)) =
      packMid (refPole m : V) (outerCollar (backChart m) q) :=
  K.point_middle_of_mem (outerCollar_mem_closedBall _ h0 h1) hq

/-- The middle sheet at the far cut is the calibrated reading of the raw
collar point in the coordinate `sigma ∘ fold` of the far face. -/
theorem NearCorrection.sheetReads_far_middle (K : NearCorrection m) {q : P}
    (hq : q ∈ K.farSheet) (h0 : 0 ≤ q.1) (h1 : q.1 ≤ 1) :
    SheetReads (norm_refPole (m:=m)) true (outerCollar (backChart m) q)
      (sigma (refPole m : V) (fold (refPole m : V)
        (K.point (Attachment.middle (refMiddle m) (refEnd m)
          (outerCollar (backChart m) q))))) := by
  rw [K.point_far hq h0 h1]
  exact TubeFaces.sheetReads_far_middle norm_refPole (outerCollar_mem_closedBall _ h0 h1)

/-- The end sheet at the far cut is the calibrated reading in the same
coordinate. -/
theorem NearCorrection.sheetReads_far_tip (K : NearCorrection m) {w : V}
    (hw : w ∈ closedBall (0:V) 1) :
    SheetReads (norm_refPole (m:=m)) false w
      (sigma (refPole m : V) (fold (refPole m : V)
        (K.point (Attachment.tip (refMiddle m) (refEnd m) true w)))) := by
  rw [K.point_tip true hw]
  exact TubeFaces.sheetReads_far_tip norm_refPole hw

/-! ### The punctured picture -/

theorem NearCorrection.holes (K : NearCorrection m) (Y : Bool → SmoothDiskEmbedding (m+1))
    (i : Bool) : K.toBallMatch.C i '' (Y i).image = (Y i).image := image_id _

/-- The self-map of the reference attachment keeps the punctured
attachment, for arbitrary holes strictly inside the ends. -/
theorem NearCorrection.image_punctured (K : NearCorrection m)
    (Y : Bool → SmoothDiskEmbedding (m+1)) (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:V) 1) :
    K.toBallMatch.homeomorph '' Attachment.punctured (refMiddle m) (refEnd m) Y =
      Attachment.punctured (refMiddle m) (refEnd m) Y :=
  K.toBallMatch.image_punctured inside (K.holes Y)

/-- The corrected placement of the punctured attachment is the closed unit
ball with the interiors of the two placed holes removed, as before the
correction. -/
theorem NearCorrection.point_image_punctured (K : NearCorrection m)
    (Y : Bool → SmoothDiskEmbedding (m+1)) (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:V) 1) :
    K.point '' Attachment.punctured (refMiddle m) (refEnd m) Y =
      closedBall (0:V) 1 \ (interior (placedHole false (Y false) (inside false)).image ∪
        interior (placedHole true (Y true) (inside true)).image) :=
  K.toBallMatch.ballPoint_image_punctured inside inside (K.holes Y)

theorem NearCorrection.point_image_punctured_eq_refPoint (K : NearCorrection m)
    (Y : Bool → SmoothDiskEmbedding (m+1)) (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:V) 1) :
    K.point '' Attachment.punctured (refMiddle m) (refEnd m) Y =
      refPoint m '' Attachment.punctured (refMiddle m) (refEnd m) Y := by
  rw [K.point_image_punctured Y inside,refPoint_image_punctured Y inside]

/-- The labeled boundary of each hole is placed onto the frontier of the
placed hole, as before the correction. -/
theorem NearCorrection.point_image_holeBoundary (K : NearCorrection m)
    (Y : Bool → SmoothDiskEmbedding (m+1)) (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:V) 1)
    (i : Bool) :
    K.point '' Attachment.holeBoundary (refMiddle m) (refEnd m) i (Y i) =
      frontier (placedHole i (Y i) (inside i)).image :=
  K.toBallMatch.ballPoint_image_holeBoundary inside inside (K.holes Y) i

/-- Each annular piece is placed onto the placed end with the interior of
its hole removed, as before the correction. -/
theorem NearCorrection.point_image_annulus (K : NearCorrection m)
    (Y : Bool → SmoothDiskEmbedding (m+1)) (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:V) 1)
    (i : Bool) :
    K.point '' Attachment.annulus (refMiddle m) (refEnd m) i (Y i) =
      refEndPack m i '' closedBall (0:V) 1 \ interior (placedHole i (Y i) (inside i)).image :=
  K.toBallMatch.ballPoint_image_annulus inside (K.holes Y) i

/-- The middle disk is placed onto the middle piece, as before the
correction. -/
theorem NearCorrection.point_image_middle (K : NearCorrection m) :
    K.point '' (Attachment.middle (refMiddle m) (refEnd m) '' closedBall (0:V) 1) =
      mid (refPole m : V) :=
  K.toBallMatch.ballPoint_image_middle

/-! ### The corrected reference placement -/

/-- The corrected placement of the reference three-disk attachment.

There is a ball-preserving matching `M` of the reference attachment with
itself, the identity on both ends and on the unit sphere of the middle
disk, such that the placement `M.ballPoint` onto the closed unit ball

* is `packMid ∘ M.A` on the middle disk and `refEndPack i` on the end `i`;
* on an open neighborhood `Wn` of the whole closed near face, at levels
  `0 ≤ t`, places the near sheet `(1 - t) • nearChart x` of the middle disk
  at the point of the middle piece whose fold is `(1 - t) • backChart x`;
* places the point `w` of the near end at the point of the near end whose
  mirror image has fold `w`;
* on an open neighborhood `Wf` of the whole closed far face, at levels
  `0 ≤ t`, places the far sheet of the middle disk by `packMid`, as before
  the correction. -/
theorem exists_corrected_reference_placement :
    ∃ (M : BallMatch (refMiddle m) (refMiddle m) (refEnd m) (refEnd m)) (Wn Wf : Set P),
      (∀ i v, M.C i v = v) ∧ (∀ z : V, ‖z‖ = 1 → M.A z = z) ∧
      (∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.middle (refMiddle m) (refEnd m) v) =
          packMid (refPole m : V) (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.tip (refMiddle m) (refEnd m) i v) = refEndPack m i v) ∧
      IsOpen Wn ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ Wn ∧
      IsOpen Wf ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ Wf ∧
      (∀ q ∈ Wn, 0 ≤ q.1 → q.1 < 1 ∧ q.2 ∈ nearDomain m ∧
        M.ballPoint (Attachment.middle (refMiddle m) (refEnd m)
          (outerCollar (nearChart m) q)) ∈ mid (refPole m : V) ∧
        fold (refPole m : V) (M.ballPoint (Attachment.middle (refMiddle m) (refEnd m)
          (outerCollar (nearChart m) q))) = outerCollar (backChart m) q) ∧
      (∀ w ∈ closedBall (0:V) 1,
        M.ballPoint (Attachment.tip (refMiddle m) (refEnd m) false w) ∈ end0 (refPole m : V) ∧
        fold (refPole m : V) (mirror (refPole m : V)
          (M.ballPoint (Attachment.tip (refMiddle m) (refEnd m) false w))) = w) ∧
      ∀ q ∈ Wf, 0 ≤ q.1 → q.1 ≤ 1 →
        M.ballPoint (Attachment.middle (refMiddle m) (refEnd m)
          (outerCollar (backChart m) q)) =
            packMid (refPole m : V) (outerCollar (backChart m) q) := by
  obtain ⟨K⟩ := nonempty_nearCorrection (m:=m)
  refine ⟨K.toBallMatch,K.nearSheet,K.farSheet,fun _ _ => rfl,K.sphere,
    fun v hv => K.point_middle hv,fun i v hv => K.point_tip i hv,K.isOpen_nearSheet,
    K.face_subset_nearSheet,K.isOpen_farSheet,K.face_subset_farSheet,?_,
    fun w hw => K.unfold_point_tip_near hw,fun q hq h0 h1 => K.point_far hq h0 h1⟩
  intro q hq h0
  have c := K.collar q hq.1
  exact ⟨(abs_lt.mp c.1).2,c.2.1,K.fold_point_near hq h0⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.nonempty_nearCorrection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.toBallMatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.ballHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.fold_point_near,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.unfold_point_tip_near,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.sheetReads_near_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.sheetReads_near_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_far,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.sheetReads_far_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.sheetReads_far_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_image_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_image_holeBoundary,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.point_image_annulus,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_corrected_reference_placement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
