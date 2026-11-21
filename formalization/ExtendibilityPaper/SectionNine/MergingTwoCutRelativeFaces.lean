import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoProfile
import ExtendibilityPaper.SectionNine.MergingSmoothMaxContact
import ExtendibilityPaper.SectionNine.MergingAttachContinuationDisk

/-!
# The two flat cut faces of the rounded middle disk

The rounded middle of the merging tube is `loweredBody χ (b/16)`. At the cut
of cap `j` its boundary contains a flat part of the cutting disk: the points
of the cutting disk at depth at least `c·b` from the wall.

* `cutFace j`: the attaching disk of cap `j` at scale `7b/8` and depth
  parameter `cutFaceDepth c = (16 + 64c)/49 - 5/16`. It is the set of points
  of the raised cap at height `7b/16` with `V_j ≤ -c·b`
  (`mem_cutFace_iff`).
* `cutFace_eq_lowered_inter`: the face is exactly the intersection of the
  rounded middle with the raised cap at the cutting height. So the face is
  determined by the middle disk and the cut; it is not a chosen subdisk.
* `cutFace_subset_frontier`: the face lies in the frontier of the rounded
  middle.
* `lowered_inter_ends`: the rounded middle meets the two closed ends of the
  cut tube exactly in the two faces.
* `disjoint_cutFace`: the two faces are disjoint.
* `mem_cutFace_collar`, `lowered_of_face_collar`, `not_lowered_above`: in an
  adapted cut collar the face is the central slice over
  `{V_j (Φ (v,0)) ≤ -c·b}`, the product of that set with `(-b/48, 0]` lies in
  the rounded middle, and no collar point above the cut is in it.

The depth parameter is in the range `(0, 1/32]` for `c ≤ 1/128`, so each
face is a smooth closed disk by the theorem on attaching disks.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- The depth parameter of the flat cut face at scale `7b/8`. -/
def cutFaceDepth (c : ℝ) : ℝ := (16 + 64*c)/49 - 5/16

theorem cutFaceDepth_pos {c : ℝ} (hc : 0 < c) : 0 < cutFaceDepth c := by
  unfold cutFaceDepth
  linarith

theorem cutFaceDepth_le {c : ℝ} (hc : c ≤ 1/128) : cutFaceDepth c ≤ 1/32 := by
  unfold cutFaceDepth
  linarith

theorem cutFaceDepth_ge {c : ℝ} (hc : 0 ≤ c) : 11/784 ≤ cutFaceDepth c := by
  unfold cutFaceDepth
  linarith

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The flat cut face of the rounded middle at the cut of cap `j`. -/
def cutFace (j : Bool) (b c : ℝ) : Set (Ambient d) :=
  attachingDisk F i ν hs tube j (7*b/8) (cutFaceDepth c)

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
include H

/-- The face is the part of the raised cap at the cutting height at depth
at least `c·b` from the wall. -/
theorem mem_cutFace_iff (j : Bool) (x : Ambient d) :
    x ∈ cutFace F i ν hs tube j b c ↔ ∃ q ∈ cap i j,
      F.outerBoundaryMap ν hs tube (7*b/16) q = x ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ -(c*b) := by
  have hb := H.hb
  have hbs := H.hbs
  have hb' : 0 < 7*b/8 := by positivity
  have hbs' : 7*b/8 ≤ s/4 := by linarith
  have hc' := cutFaceDepth_pos H.hc0
  have scale : 7*b/8/2 = 7*b/16 := by ring
  have hns : |7*b/16| < s := by
    rw [abs_of_pos (by positivity)]
    linarith
  have height : ∀ q : Boundary d, F.signedNormalHeight outN outTube
      (F.outerBoundaryMap ν hs tube (7*b/16) q) = 7*b/16 := fun q =>
    F.signedNormalHeight_normalTube outN outTube q (7*b/16) hns
  have level : (5/16 + cutFaceDepth c)*(7*b/8)^2 = b^2/4 + c*b^2 := by
    unfold cutFaceDepth
    ring
  have key : ∀ q : Boundary d, q ∈ attachingBase F i ν hs tube j (7*b/8) (cutFaceDepth c) ↔
      q ∈ cap i j ∧ seamWall F outN outTube (F.boundaryMap '' rim i j) b
        (F.outerBoundaryMap ν hs tube (7*b/16) q) ≤ -(c*b) := by
    intro q
    have h := mem_attachingBase_iff_distance F i ν hs tube j hb' hbs' hc' q
    rw [scale,level] at h
    rw [h]
    apply and_congr_right
    intro _
    rw [seamWall,trenchFunction,height q,div_le_iff₀ hb]
    constructor <;> intro hw <;> nlinarith
  unfold cutFace attachingDisk
  rw [scale]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q,((key q).mp hq).1,rfl,((key q).mp hq).2⟩
  · rintro ⟨q,hq,rfl,hw⟩
    exact ⟨q,(key q).mpr ⟨hq,hw⟩,rfl⟩

/-- The two faces are disjoint. -/
theorem disjoint_cutFace :
    Disjoint (cutFace F i ν hs tube false b c) (cutFace F i ν hs tube true b c) :=
  disjoint_attachingDisk F i ν hs tube H.sep (by linarith [H.hb] : (0:ℝ) < 7*b/8)
    (by linarith [H.hb,H.hbs])

section Collar
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
include C

/-- The central slice of a cut collar is the raised cap in the tube. -/
theorem collar_center_slice :
    Φ '' (closedBall 0 R ×ˢ {0}) = (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ T := by
  have hb := H.hb
  have h := C.slice 0 ⟨by linarith,by linarith⟩
  rwa [add_zero] at h

/-- In a cut collar the face is the central slice at depth at least `c·b`. -/
theorem mem_cutFace_collar {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) :
    Φ (v,0) ∈ cutFace F i ν hs tube j b c ↔
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
  constructor
  · intro hx
    obtain ⟨q,-,-,hw⟩ := (mem_cutFace_iff F i ν hs tube H j _).mp hx
    exact hw
  · intro hw
    have hmem : Φ (v,0) ∈ (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ T := by
      rw [← collar_center_slice F i ν hs tube H C]
      exact ⟨(v,0),⟨hv,rfl⟩,rfl⟩
    obtain ⟨⟨q,hq,hqe⟩,-⟩ := hmem
    exact (mem_cutFace_iff F i ν hs tube H j _).mpr ⟨q,hq,hqe,hw⟩

/-- No collar point above the cut is in the rounded middle. -/
theorem not_lowered_above {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (b/48)) :
    Φ (v,t) ∉ loweredBody F i ν hs tube b c χ (b/16) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  intro hmem
  have h := (lowered_iff_rounded_in_collar F i ν hs tube H bound sel C hv
    ⟨by linarith [ht.1],ht.2⟩).mp hmem
  linarith [(le_smoothMax_left pos t _).trans h,ht.1]

/-- In an adapted collar the product of the face with the lower half of the
collar lies in the rounded middle. -/
theorem lowered_of_face_collar (hc : c ≤ 1/128)
    (A : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ) {χ : Ambient d → ℝ}
    (bound : ∀ y,χ y ∈ Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R)
    (hw : seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b)) {t : ℝ}
    (ht : t ∈ Ioc (-(b/48)) 0) :
    Φ (v,t) ∈ loweredBody F i ν hs tube b c χ (b/16) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  rw [lowered_iff_profile F i ν hs tube H A hc bound sel C hv ⟨ht.1,by linarith [ht.2]⟩]
  exact CutReassembly.smoothMax_nonpos_of_deep pos ht.2 (by linarith) (Or.inr hw)

end Collar

/-- **The face is the rounded middle on the raised cap at the cutting
height.** -/
theorem cutFace_eq_lowered_inter {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) (j : Bool) :
    cutFace F i ν hs tube j b c = loweredBody F i ν hs tube b c χ (b/16) ∩
      (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  obtain ⟨R,-,Φ,-,C32⟩ := exists_fixed_cut_collar F i ν hs tube H j
  have C := C32.mono F i ν hs tube (by linarith : b/48 ≤ b/32)
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
  have slice0 := collar_center_slice F i ν hs tube H C
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,rfl,hw⟩ := (mem_cutFace_iff F i ν hs tube H j x).mp hx
    have hT : F.outerBoundaryMap ν hs tube (7*b/16) q ∈ T :=
      mem_tube_of_wall_nonpos F i ν hs tube H j hq (n := 7*b/16)
        (by rw [sub_self,abs_zero]; positivity) (hw.trans (by linarith))
    have hmem : F.outerBoundaryMap ν hs tube (7*b/16) q ∈ Φ '' (closedBall 0 R ×ˢ {0}) := by
      rw [slice0]
      exact ⟨⟨q,hq,rfl⟩,hT⟩
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,heq⟩ := hmem
    obtain rfl : t = 0 := ht
    refine ⟨?_,⟨q,hq,rfl⟩⟩
    rw [← heq,lowered_iff_rounded_in_collar F i ν hs tube H bound sel C hv h0,heq]
    exact (smoothMax_zero_left_nonpos_iff pos).mpr hw
  · rintro ⟨hD,⟨q,hq,rfl⟩⟩
    have hT := (lowered_subset_middle F i ν hs tube H bound sel hD).1
    have hmem : F.outerBoundaryMap ν hs tube (7*b/16) q ∈ Φ '' (closedBall 0 R ×ˢ {0}) := by
      rw [slice0]
      exact ⟨⟨q,hq,rfl⟩,hT⟩
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,heq⟩ := hmem
    obtain rfl : t = 0 := ht
    have hD' : Φ (v,0) ∈ loweredBody F i ν hs tube b c χ (b/16) := by
      rw [heq]
      exact hD
    have h := (lowered_iff_rounded_in_collar F i ν hs tube H bound sel C hv h0).mp hD'
    rw [heq] at h
    exact (mem_cutFace_iff F i ν hs tube H j _).mpr
      ⟨q,hq,rfl,(smoothMax_zero_left_nonpos_iff pos).mp h⟩

/-- **The face lies in the boundary of the rounded middle.** -/
theorem cutFace_subset_frontier {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) (j : Bool) :
    cutFace F i ν hs tube j b c ⊆ frontier (loweredBody F i ν hs tube b c χ (b/16)) := by
  have hb := H.hb
  obtain ⟨R,-,Φ,hΦ,C32⟩ := exists_fixed_cut_collar F i ν hs tube H j
  have C := C32.mono F i ν hs tube (by linarith : b/48 ≤ b/32)
  have slice0 := collar_center_slice F i ν hs tube H C
  intro x hx
  have hx' := hx
  rw [cutFace_eq_lowered_inter F i ν hs tube H bound sel j] at hx'
  obtain ⟨hD,hcap⟩ := hx'
  have hT := (lowered_subset_middle F i ν hs tube H bound sel hD).1
  have hmem : x ∈ Φ '' (closedBall 0 R ×ˢ {0}) := by
    rw [slice0]
    exact ⟨hcap,hT⟩
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := hmem
  obtain rfl : t = 0 := ht
  refine ⟨subset_closure hD,fun hint => ?_⟩
  have hcont : ContinuousAt (fun t : ℝ => Φ (v,t)) 0 :=
    (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), Φ (v,t) ∈ interior (loweredBody F i ν hs tube b c χ (b/16)) :=
    (hcont.eventually (isOpen_interior.mem_nhds hint)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (b/48) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨t,htint,htI⟩ := (hev.and hpos).exists
  exact not_lowered_above F i ν hs tube H C bound sel hv htI (interior_subset htint)

/-- **The rounded middle meets the ends of the cut tube exactly in the two
faces.** -/
theorem lowered_inter_ends {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) :
    loweredBody F i ν hs tube b c χ (b/16) ∩ raisedEndCaps F i ν hs tube b =
      ⋃ j, cutFace F i ν hs tube j b c := by
  ext x
  constructor
  · rintro ⟨hD,hend⟩
    have hmid := lowered_subset_middle F i ν hs tube H bound sel hD
    have hcut : x ∈ ⋃ j, attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
      rw [← tube_cut_intersection F i ν hs tube H]
      exact ⟨hmid,hend⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hcut
    rw [← tube_cut_eq_disk F i ν hs tube H j] at hj
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [cutFace_eq_lowered_inter F i ν hs tube H bound sel j]
    exact ⟨hD,hj.1⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [cutFace_eq_lowered_inter F i ν hs tube H bound sel j] at hj
    obtain ⟨hD,hcap⟩ := hj
    have hmid := lowered_subset_middle F i ν hs tube H bound sel hD
    have hcut : x ∈ ⋃ k, attachingDisk F i ν hs tube k (7*b/8) (11/784) := by
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [← tube_cut_eq_disk F i ν hs tube H j]
      exact ⟨hcap,hmid.1⟩
    rw [← tube_cut_intersection F i ν hs tube H] at hcut
    exact ⟨hD,hcut.2⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_cutFace_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disjoint_cutFace,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_cutFace_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowered_of_face_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutFace_eq_lowered_inter,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutFace_subset_frontier,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowered_inter_ends] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
