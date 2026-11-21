import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientRim
import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientRimChart

/-! The seam chart of the three-disk attachment over the interior of a face.

Fix a face `i` of `Attachment f h` and charts `F`, `H` of the unit sphere
which restrict to the attaching maps `f i`, `h i` on the closed unit disk.
Over the open unit disk of face parameters the two balls are glued along the
whole face, so a neighborhood of the face in the quotient is a product of the
open disk with an interval of levels. The point with seam coordinates `(t,x)`
is the point `(1 + t) • F x` of the middle disk for `t ≤ 0` and the point
`(1 - t) • H x` of end `i` for `t ≥ 0`. This is `Attachment.seamPoint`.

`SeamData.seamChart` is the open partial homeomorphism from the quotient
`Attachment f h` to `ℝ × E` whose inverse is `Attachment.seamPoint` on the
box `|t| < δ`, `‖x‖ < 1`. Its source is the image in the quotient of the
collars of the two balls over the open face. That set of representatives is
open and saturated, so the forward map descends from the two collars. Both
sheets and the open face itself lie in the source.

A map of attachments which is the turn `(t,x) ↦ (t,O x)` of the face
parameter on both collars is that same linear map in two seam charts. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open LocalRim

namespace Ordinary

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-! ### One sheet over the open face -/

/-- The collar of a ball over the open unit disk of a face chart. -/
def faceCollar (e : OpenPartialHomeomorph E S) (δ : ℝ) : Set (RoundBall.Source (m+1)) :=
  {v | 1-δ < ‖v.val‖ ∧ unitDir (basePoint (m+1)) v.val ∈ e '' ball (0:E) 1}

/-- Seam coordinates of a point of the middle disk: the level is nonpositive. -/
def innerPoint (e : OpenPartialHomeomorph E S) (v : RoundBall.Source (m+1)) : P :=
  (‖v.val‖ - 1,label e v.val)

/-- Seam coordinates of a point of an end: the level is nonnegative. -/
def outerPoint (e : OpenPartialHomeomorph E S) (v : RoundBall.Source (m+1)) : P :=
  (1 - ‖v.val‖,label e v.val)

theorem ne_zero_of_level {δ : ℝ} (hδ : δ ≤ 1) {v : RoundBall.Source (m+1)}
    (hv : 1-δ < ‖v.val‖) : v.val ≠ 0 := by
  intro h0
  rw [h0,norm_zero] at hv
  linarith

theorem isOpen_faceCollar (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) : IsOpen (faceCollar e δ) := by
  have dir : ContinuousOn (fun v : RoundBall.Source (m+1) => unitDir (basePoint (m+1)) v.val)
      {v | 1-δ < ‖v.val‖} :=
    (continuousOn_unitDir _).comp continuous_subtype_val.continuousOn
      (fun v hv => ne_zero_of_level hδ hv)
  exact dir.isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
    (e.isOpen_image_of_subset_source isOpen_ball sub)

theorem faceCollar_spec (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {v : RoundBall.Source (m+1)} (hv : v ∈ faceCollar e δ) :
    ‖label e v.val‖ < 1 ∧ ‖v.val‖ • (e (label e v.val)).val = v.val := by
  obtain ⟨hn,x,xb,ex⟩ := hv
  have lab : label e v.val = x := by
    rw [label,←ex]
    exact e.left_inv (sub xb)
  rw [lab,ex,norm_smul_unitDir _ (ne_zero_of_level hδ hn)]
  exact ⟨mem_ball_zero_iff.mp xb,rfl⟩

theorem continuousOn_label (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) :
    ContinuousOn (fun v : RoundBall.Source (m+1) => label e v.val) (faceCollar e δ) := by
  have dir : ContinuousOn (fun v : RoundBall.Source (m+1) => unitDir (basePoint (m+1)) v.val)
      (faceCollar e δ) :=
    (continuousOn_unitDir _).comp continuous_subtype_val.continuousOn
      (fun v hv => ne_zero_of_level hδ hv.1)
  refine e.continuousOn_symm.comp dir ?_
  rintro v ⟨-,x,xb,ex⟩
  change unitDir (basePoint (m+1)) v.val ∈ e.target
  rw [←ex]
  exact e.map_source (sub xb)

theorem continuousOn_innerPoint (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) : ContinuousOn (innerPoint e) (faceCollar e δ) :=
  ((continuous_norm.comp continuous_subtype_val).sub continuous_const).continuousOn.prodMk
    (continuousOn_label e hδ sub)

theorem continuousOn_outerPoint (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) : ContinuousOn (outerPoint e) (faceCollar e δ) :=
  (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).continuousOn.prodMk
    (continuousOn_label e hδ sub)

/-- The middle sheet at a level in `(-δ,0]` over an open face parameter. -/
theorem innerCollar_spec (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {p : P} (lo : -δ < p.1) (hi : p.1 ≤ 0) (hx : ‖p.2‖ < 1) :
    ∃ hv : innerCollar e p ∈ closedBall (0:V) 1,
      (⟨innerCollar e p,hv⟩ : RoundBall.Source (m+1)) ∈ faceCollar e δ ∧
      innerPoint e ⟨innerCollar e p,hv⟩ = p := by
  have nv : ‖innerCollar e p‖ = 1+p.1 := norm_innerCollar e (by linarith)
  have dirv : unitDir (basePoint (m+1)) (innerCollar e p) = e p.2 :=
    unitDir_smul _ (e p.2) (by linarith)
  have hv : innerCollar e p ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,nv]
    linarith
  have lab : label e (innerCollar e p) = p.2 := by
    rw [label,dirv]
    exact e.left_inv (sub (mem_ball_zero_iff.mpr hx))
  refine ⟨hv,⟨?_,?_⟩,Prod.ext ?_ lab⟩
  · change 1-δ < ‖innerCollar e p‖
    rw [nv]
    linarith
  · change unitDir (basePoint (m+1)) (innerCollar e p) ∈ e '' ball (0:E) 1
    rw [dirv]
    exact mem_image_of_mem e (mem_ball_zero_iff.mpr hx)
  · change ‖innerCollar e p‖ - 1 = p.1
    rw [nv]
    ring

/-- The end sheet at a level in `[0,δ)` over an open face parameter. -/
theorem outerCollar_spec (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {p : P} (lo : 0 ≤ p.1) (hi : p.1 < δ) (hx : ‖p.2‖ < 1) :
    ∃ hv : outerCollar e p ∈ closedBall (0:V) 1,
      (⟨outerCollar e p,hv⟩ : RoundBall.Source (m+1)) ∈ faceCollar e δ ∧
      outerPoint e ⟨outerCollar e p,hv⟩ = p := by
  have nv : ‖outerCollar e p‖ = 1-p.1 := norm_outerCollar e (by linarith)
  have dirv : unitDir (basePoint (m+1)) (outerCollar e p) = e p.2 :=
    unitDir_smul _ (e p.2) (by linarith)
  have hv : outerCollar e p ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,nv]
    linarith
  have lab : label e (outerCollar e p) = p.2 := by
    rw [label,dirv]
    exact e.left_inv (sub (mem_ball_zero_iff.mpr hx))
  refine ⟨hv,⟨?_,?_⟩,Prod.ext ?_ lab⟩
  · change 1-δ < ‖outerCollar e p‖
    rw [nv]
    linarith
  · change unitDir (basePoint (m+1)) (outerCollar e p) ∈ e '' ball (0:E) 1
    rw [dirv]
    exact mem_image_of_mem e (mem_ball_zero_iff.mpr hx)
  · change 1 - ‖outerCollar e p‖ = p.1
    rw [nv]
    ring

theorem innerCollar_innerPoint (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {v : RoundBall.Source (m+1)} (hv : v ∈ faceCollar e δ) :
    innerCollar e (innerPoint e v) = v.val := by
  change (1 + (‖v.val‖ - 1)) • (e (label e v.val)).val = v.val
  rw [show 1 + (‖v.val‖ - 1) = ‖v.val‖ by ring]
  exact (faceCollar_spec e hδ sub hv).2

theorem outerCollar_outerPoint (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : δ ≤ 1)
    (sub : ball (0:E) 1 ⊆ e.source) {v : RoundBall.Source (m+1)} (hv : v ∈ faceCollar e δ) :
    outerCollar e (outerPoint e v) = v.val := by
  change (1 - (1 - ‖v.val‖)) • (e (label e v.val)).val = v.val
  rw [show 1 - (1 - ‖v.val‖) = ‖v.val‖ by ring]
  exact (faceCollar_spec e hδ sub hv).2

theorem boundary_mem_faceCollar (e : OpenPartialHomeomorph E S) {δ : ℝ} (hδ : 0 < δ) (n : S) :
    RoundBall.boundaryInclusion (m+1) n ∈ faceCollar e δ ↔ n ∈ e '' ball (0:E) 1 := by
  have nn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  change 1-δ < ‖n.val‖ ∧ unitDir (basePoint (m+1)) n.val ∈ e '' ball (0:E) 1 ↔ _
  rw [unitDir_sphere,nn]
  exact ⟨fun hn => hn.2,fun hn => ⟨by linarith,hn⟩⟩

theorem face_mem_image_ball (e : OpenPartialHomeomorph E S)
    (sub : closedBall (0:E) 1 ⊆ e.source) (x : RoundBall.Source m) :
    e x.val ∈ e '' ball (0:E) 1 ↔ ‖x.val‖ < 1 := by
  constructor
  · rintro ⟨y,yb,eq⟩
    have same := e.injOn (sub (ball_subset_closedBall yb)) (sub x.property) eq
    rw [←same]
    exact mem_ball_zero_iff.mp yb
  · exact fun hx => mem_image_of_mem e (mem_ball_zero_iff.mpr hx)

theorem innerPoint_face (e : OpenPartialHomeomorph E S) {x : E} (xs : x ∈ e.source) :
    innerPoint e (RoundBall.boundaryInclusion (m+1) (e x)) = (0,x) := by
  refine Prod.ext ?_ ?_
  · change ‖(e x).val‖ - 1 = 0
    rw [mem_sphere_zero_iff_norm.mp (e x).property,sub_self]
  · change label e (e x).val = x
    rw [label,unitDir_sphere]
    exact e.left_inv xs

theorem outerPoint_face (e : OpenPartialHomeomorph E S) {x : E} (xs : x ∈ e.source) :
    outerPoint e (RoundBall.boundaryInclusion (m+1) (e x)) = (0,x) := by
  refine Prod.ext ?_ ?_
  · change 1 - ‖(e x).val‖ = 0
    rw [mem_sphere_zero_iff_norm.mp (e x).property,sub_self]
  · change label e (e x).val = x
    rw [label,unitDir_sphere]
    exact e.left_inv xs

/-! ### The seam chart -/

/-- Charts of the sphere around the two sides of face `i`, defined on the
closed unit disk of parameters, and a depth `δ`. The two faces of the middle
disk are disjoint. -/
structure SeamData (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)) (i : Bool) where
  F : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1))
  H : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1))
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  sourceF : closedBall (0:Ambient m) 1 ⊆ F.source
  sourceH : closedBall (0:Ambient m) 1 ⊆ H.source
  faceF : ∀ x : RoundBall.Source m, F x.val = f i x
  faceH : ∀ x : RoundBall.Source m, H x.val = h i x
  apart : Disjoint (range (f i)) (range (f (!i)))

namespace SeamData
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {i : Bool}
variable (D : SeamData f h i)

theorem subF : ball (0:E) 1 ⊆ D.F.source := ball_subset_closedBall.trans D.sourceF

theorem subH : ball (0:E) 1 ⊆ D.H.source := ball_subset_closedBall.trans D.sourceH

/-- The representatives over the seam neighborhood: the collar of the middle
disk and the collar of end `i` over the open face. -/
def pre : Set (Disks m) :=
  {a | Sum.elim (fun v => v ∈ faceCollar D.F D.δ)
    (fun q => q.1 = i ∧ q.2 ∈ faceCollar D.H D.δ) a}

/-- The seam coordinates of a representative. -/
def preMap : Disks m → ℝ × Ambient m :=
  Sum.elim (innerPoint D.F) (fun q => outerPoint D.H q.2)

theorem isOpen_pre : IsOpen D.pre := by
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_faceCollar D.F D.δ_le D.subF
  · exact ((isOpen_discrete {i}).preimage continuous_fst).inter
      ((isOpen_faceCollar D.H D.δ_le D.subH).preimage continuous_snd)

theorem continuousOn_preMap : ContinuousOn D.preMap D.pre := by
  have left := continuousOn_innerPoint D.F D.δ_le D.subF
  have right := continuousOn_outerPoint D.H D.δ_le D.subH
  intro a ha
  apply ContinuousAt.continuousWithinAt
  rcases a with v | ⟨j,v⟩
  · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff (g := D.preMap)).mp
      (left.continuousAt ((isOpen_faceCollar D.F D.δ_le D.subF).mem_nhds ha))
  · have hv : v ∈ faceCollar D.H D.δ := ha.2
    have at_v := right.continuousAt ((isOpen_faceCollar D.H D.δ_le D.subH).mem_nhds hv)
    exact (Topology.IsOpenEmbedding.inr.continuousAt_iff (g := D.preMap)).mp
      (ContinuousAt.comp (g := outerPoint D.H) (f := Prod.snd) (x := (j,v))
        at_v continuous_snd.continuousAt)

/-- At face `i` the two glued representatives lie over the seam neighborhood
together, exactly when the face parameter is in the open disk, and have the
same seam coordinates. -/
theorem seam_face (x : RoundBall.Source m) :
    (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x)) ∈ D.pre ↔ ‖x.val‖ < 1) ∧
    (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x)) ∈ D.pre ↔ ‖x.val‖ < 1) ∧
    D.preMap (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x))) = (0,x.val) ∧
    D.preMap (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x))) = (0,x.val) := by
  have eF := D.faceF x
  have eH := D.faceH x
  refine ⟨?_,?_,?_,?_⟩
  · change RoundBall.boundaryInclusion (m+1) (f i x) ∈ faceCollar D.F D.δ ↔ _
    rw [boundary_mem_faceCollar _ D.δ_pos,←eF,face_mem_image_ball _ D.sourceF]
  · change (i = i ∧ RoundBall.boundaryInclusion (m+1) (h i x) ∈ faceCollar D.H D.δ) ↔ _
    rw [boundary_mem_faceCollar _ D.δ_pos,←eH,face_mem_image_ball _ D.sourceH]
    exact ⟨fun hx => hx.2,fun hx => ⟨rfl,hx⟩⟩
  · change innerPoint D.F (RoundBall.boundaryInclusion (m+1) (f i x)) = _
    rw [←eF,innerPoint_face _ (D.sourceF x.property)]
  · change outerPoint D.H (RoundBall.boundaryInclusion (m+1) (h i x)) = _
    rw [←eH,outerPoint_face _ (D.sourceH x.property)]

/-- The other face has no representative over the seam neighborhood. -/
theorem seam_other {j : Bool} (hj : j ≠ i) (x : RoundBall.Source m) :
    Sum.inl (RoundBall.boundaryInclusion (m+1) (f j x)) ∉ D.pre ∧
      Sum.inr (j,RoundBall.boundaryInclusion (m+1) (h j x)) ∉ D.pre := by
  have other : j = !i := Bool.eq_not_of_ne hj
  constructor
  · intro ha
    change RoundBall.boundaryInclusion (m+1) (f j x) ∈ faceCollar D.F D.δ at ha
    rw [boundary_mem_faceCollar _ D.δ_pos] at ha
    obtain ⟨y,yb,eq⟩ := ha
    have inFace : f j x ∈ range (f i) :=
      ⟨⟨y,ball_subset_closedBall yb⟩,(D.faceF ⟨y,ball_subset_closedBall yb⟩).symm.trans eq⟩
    exact Set.disjoint_left.mp D.apart inFace ⟨x,by rw [other]⟩
  · exact fun hb => hj hb.1

/-- The set of representatives is saturated, and the seam coordinates are
constant on the classes it meets. -/
theorem seam_pre {a b : Disks m} (r : Seam f h a b) :
    (a ∈ D.pre ↔ b ∈ D.pre) ∧ (a ∈ D.pre → D.preMap a = D.preMap b) := by
  cases r with
  | glue j x =>
    by_cases hj : j = i
    · subst hj
      obtain ⟨mF,mH,vF,vH⟩ := D.seam_face x
      exact ⟨mF.trans mH.symm,fun _ => vF.trans vH.symm⟩
    · have no := D.seam_other hj x
      exact ⟨⟨fun ha => (no.1 ha).elim,fun hb => (no.2 hb).elim⟩,fun ha => (no.1 ha).elim⟩

/-- The seam neighborhood in the attachment. -/
def source : Set (Attachment f h) :=
  {q | Quot.lift (fun a => a ∈ D.pre) (fun _ _ r => propext (D.seam_pre r).1) q}

/-- The seam neighborhood is the image of the two collars, and no other
representative lies over it. -/
theorem preimage_source : Quot.mk (Seam f h) ⁻¹' D.source = D.pre := rfl

theorem isOpen_source : IsOpen D.source :=
  (isQuotientMap_quot_mk (r := Seam f h)).isOpen_preimage.mp D.isOpen_pre

/-- The topology of the seam neighborhood is the quotient topology of the two
collars. -/
theorem isQuotientMap_restrict :
    IsQuotientMap (D.source.restrictPreimage (Quot.mk (Seam f h))) :=
  (isQuotientMap_quot_mk (r := Seam f h)).restrictPreimage_isOpen D.isOpen_source

open Classical in
/-- The seam chart as a map of the attachment. -/
def toFun : Attachment f h → ℝ × Ambient m :=
  Quot.lift (fun a => if a ∈ D.pre then D.preMap a else 0) (fun a b r => by
    have s := D.seam_pre r
    by_cases ha : a ∈ D.pre
    · have hb := s.1.mp ha
      simp only [ha,hb,↓reduceIte]
      exact s.2 ha
    · have hb : b ∉ D.pre := fun hb => ha (s.1.mpr hb)
      simp only [ha,hb,↓reduceIte])

theorem toFun_mk {a : Disks m} (ha : a ∈ D.pre) : D.toFun (Quot.mk _ a) = D.preMap a := by
  classical
  exact (by simp only [ha,↓reduceIte] :
    (if a ∈ D.pre then D.preMap a else (0 : ℝ × Ambient m)) = D.preMap a)

/-- The box of seam coordinates: levels in `(-δ,δ)` over the open face. -/
def target : Set (ℝ × Ambient m) := {p | -D.δ < p.1 ∧ p.1 < D.δ ∧ ‖p.2‖ < 1}

theorem isOpen_target : IsOpen D.target :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))

theorem seamPoint_of_le {p : P} (hp : p.1 ≤ 0) :
    Attachment.seamPoint f h i D.F D.H p = Attachment.middle f h (innerCollar D.F p) := by
  simp only [Attachment.seamPoint,hp,↓reduceIte]

theorem seamPoint_of_gt {p : P} (hp : ¬ p.1 ≤ 0) :
    Attachment.seamPoint f h i D.F D.H p = Attachment.tip f h i (outerCollar D.H p) := by
  simp only [Attachment.seamPoint,hp,↓reduceIte]

/-- On the closed face both sheets give the same point of the attachment. -/
theorem sheets_agree {p : P} (level : p.1 = 0) (hx : ‖p.2‖ ≤ 1) :
    Attachment.middle f h (innerCollar D.F p) = Attachment.tip f h i (outerCollar D.H p) := by
  let x : RoundBall.Source m := ⟨p.2,mem_closedBall_zero_iff.mpr hx⟩
  have e₁ : innerCollar D.F p = (f i x).val := by
    rw [←D.faceF x,innerCollar,level,add_zero,one_smul]
  have e₂ : outerCollar D.H p = (h i x).val := by
    rw [←D.faceH x,outerCollar,level,sub_zero,one_smul]
  rw [e₁,e₂]
  exact Attachment.middle_face f h i x

/-- Each point of the box has a representative in a collar. -/
theorem seamPoint_spec {p : P} (hp : p ∈ D.target) :
    ∃ a ∈ D.pre, Attachment.seamPoint f h i D.F D.H p = Quot.mk _ a ∧ D.preMap a = p := by
  by_cases s : p.1 ≤ 0
  · obtain ⟨hv,hc,sp⟩ := innerCollar_spec D.F D.δ_le D.subF hp.1 s hp.2.2
    exact ⟨Sum.inl ⟨_,hv⟩,hc,(D.seamPoint_of_le s).trans (middle_eq_mk f h hv),sp⟩
  · obtain ⟨hv,hc,sp⟩ := outerCollar_spec D.H D.δ_le D.subH (lt_of_not_ge s).le hp.2.1 hp.2.2
    exact ⟨Sum.inr (i,⟨_,hv⟩),⟨rfl,hc⟩,(D.seamPoint_of_gt s).trans (tip_eq_mk f h i hv),sp⟩

theorem preMap_mem_target {a : Disks m} (ha : a ∈ D.pre) : D.preMap a ∈ D.target := by
  rcases a with v | ⟨j,v⟩
  · have hv : v ∈ faceCollar D.F D.δ := ha
    have v1 : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
    have big : 1 - D.δ < ‖v.val‖ := hv.1
    refine ⟨?_,?_,(faceCollar_spec D.F D.δ_le D.subF hv).1⟩
    · change -D.δ < ‖v.val‖ - 1
      linarith
    · change ‖v.val‖ - 1 < D.δ
      linarith [D.δ_pos]
  · have hv : v ∈ faceCollar D.H D.δ := ha.2
    have v1 : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
    have big : 1 - D.δ < ‖v.val‖ := hv.1
    refine ⟨?_,?_,(faceCollar_spec D.H D.δ_le D.subH hv).1⟩
    · change -D.δ < 1 - ‖v.val‖
      linarith [D.δ_pos]
    · change 1 - ‖v.val‖ < D.δ
      linarith

theorem seamPoint_preMap {a : Disks m} (ha : a ∈ D.pre) :
    Attachment.seamPoint f h i D.F D.H (D.preMap a) = Quot.mk _ a := by
  rcases a with v | ⟨j,v⟩
  · have hv : v ∈ faceCollar D.F D.δ := ha
    have level : (innerPoint D.F v).1 ≤ 0 :=
      sub_nonpos.mpr (mem_closedBall_zero_iff.mp v.property)
    change Attachment.seamPoint f h i D.F D.H (innerPoint D.F v) = _
    rw [D.seamPoint_of_le level,innerCollar_innerPoint D.F D.δ_le D.subF hv]
    exact congrArg (fun w => Quot.mk _ (Sum.inl w)) (RoundBall.sourceRetraction_coe (m+1) v)
  · obtain ⟨rfl,hv⟩ := ha
    have last : Attachment.tip f h j (outerCollar D.H (outerPoint D.H v)) =
        Quot.mk _ (Sum.inr (j,v)) := by
      rw [outerCollar_outerPoint D.H D.δ_le D.subH hv]
      exact congrArg (fun w => Quot.mk _ (Sum.inr (j,w)))
        (RoundBall.sourceRetraction_coe (m+1) v)
    change Attachment.seamPoint f h j D.F D.H (outerPoint D.H v) = _
    by_cases level : (outerPoint D.H v).1 ≤ 0
    · have nonneg : 0 ≤ (outerPoint D.H v).1 :=
        sub_nonneg.mpr (mem_closedBall_zero_iff.mp v.property)
      rw [D.seamPoint_of_le level,D.sheets_agree (le_antisymm level nonneg)
        (faceCollar_spec D.H D.δ_le D.subH hv).1.le]
      exact last
    · rw [D.seamPoint_of_gt level]
      exact last

set_option synthInstance.maxHeartbeats 400000 in
theorem continuousOn_innerCollar (e : OpenPartialHomeomorph E S) :
    ContinuousOn (fun p : P => innerCollar e p) {p | p.2 ∈ e.source} :=
  (continuous_const.add continuous_fst).continuousOn.smul
    (continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp)))

set_option synthInstance.maxHeartbeats 400000 in
theorem continuousOn_outerCollar (e : OpenPartialHomeomorph E S) :
    ContinuousOn (fun p : P => outerCollar e p) {p | p.2 ∈ e.source} :=
  (continuous_const.sub continuous_fst).continuousOn.smul
    (continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp)))

theorem continuousOn_seamPoint :
    ContinuousOn (Attachment.seamPoint f h i D.F D.H) D.target := by
  have below : closure {p : P | p.1 ≤ 0} ⊆ {p : P | p.1 ≤ 0} :=
    closure_minimal (subset_refl _) (isClosed_le continuous_fst continuous_const)
  have above : closure {p : P | ¬ p.1 ≤ 0} ⊆ {p : P | 0 ≤ p.1} :=
    closure_minimal (fun p hp => (lt_of_not_ge hp).le)
      (isClosed_le continuous_const continuous_fst)
  have mid : ContinuousOn (fun p : P => Attachment.middle f h (innerCollar D.F p))
      (D.target ∩ closure {p : P | p.1 ≤ 0}) :=
    ContinuousOn.comp (g := Attachment.middle f h) (f := fun p : P => innerCollar D.F p)
      (t := closedBall (0:V) 1) (continuousOn_middle f h)
      ((continuousOn_innerCollar D.F).mono
        (fun p hp => D.subF (mem_ball_zero_iff.mpr hp.1.2.2)))
      (fun p hp => by
        have level : p.1 ≤ 0 := below hp.2
        have lo : -D.δ < p.1 := hp.1.1
        change innerCollar D.F p ∈ closedBall (0:V) 1
        rw [mem_closedBall_zero_iff,norm_innerCollar D.F (by linarith [D.δ_le])]
        linarith)
  have tip : ContinuousOn (fun p : P => Attachment.tip f h i (outerCollar D.H p))
      (D.target ∩ closure {p : P | ¬ p.1 ≤ 0}) :=
    ContinuousOn.comp (g := Attachment.tip f h i) (f := fun p : P => outerCollar D.H p)
      (t := closedBall (0:V) 1) (continuousOn_tip f h i)
      ((continuousOn_outerCollar D.H).mono
        (fun p hp => D.subH (mem_ball_zero_iff.mpr hp.1.2.2)))
      (fun p hp => by
        have level : 0 ≤ p.1 := above hp.2
        have hi : p.1 < D.δ := hp.1.2.1
        change outerCollar D.H p ∈ closedBall (0:V) 1
        rw [mem_closedBall_zero_iff,norm_outerCollar D.H (by linarith [D.δ_le])]
        linarith)
  change ContinuousOn (fun p : P =>
    if p.1 ≤ 0 then Attachment.middle f h (innerCollar D.F p)
    else Attachment.tip f h i (outerCollar D.H p)) D.target
  refine ContinuousOn.if (p := fun p : P => p.1 ≤ 0) ?_ mid tip
  rintro p ⟨hp,front⟩
  have level : p.1 = 0 := frontier_le_subset_eq continuous_fst continuous_const front
  exact D.sheets_agree level hp.2.2.le

/-- The chart of the attachment over the interior of face `i`, in seam
coordinates. -/
def seamChart : OpenPartialHomeomorph (Attachment f h) (ℝ × Ambient m) where
  toFun := D.toFun
  invFun := Attachment.seamPoint f h i D.F D.H
  source := D.source
  target := D.target
  map_source' q := Quot.inductionOn q fun a ha => by
    rw [D.toFun_mk ha]
    exact D.preMap_mem_target ha
  map_target' p hp := by
    obtain ⟨a,ha,eq,-⟩ := D.seamPoint_spec hp
    rw [eq]
    exact ha
  left_inv' q := Quot.inductionOn q fun a ha => by
    rw [D.toFun_mk ha]
    exact D.seamPoint_preMap ha
  right_inv' p hp := by
    obtain ⟨a,ha,eq,val⟩ := D.seamPoint_spec hp
    rw [eq,D.toFun_mk ha]
    exact val
  open_source := D.isOpen_source
  open_target := D.isOpen_target
  continuousOn_toFun :=
    ((isQuotientMap_quot_mk (r := Seam f h)).continuousOn_isOpen_iff D.isOpen_source).mpr
      (D.continuousOn_preMap.congr fun _ ha => D.toFun_mk ha)
  continuousOn_invFun := D.continuousOn_seamPoint

/-- The inverse of the seam chart is the seam parametrization. -/
theorem seamChart_symm (p : P) : D.seamChart.symm p = Attachment.seamPoint f h i D.F D.H p :=
  rfl

/-- The seam chart on the middle sheet. -/
theorem seamChart_middle {p : P} (lo : -D.δ < p.1) (hi : p.1 ≤ 0) (hx : ‖p.2‖ < 1) :
    Attachment.middle f h (innerCollar D.F p) ∈ D.seamChart.source ∧
      D.seamChart (Attachment.middle f h (innerCollar D.F p)) = p := by
  have hp : p ∈ D.seamChart.target := ⟨lo,by linarith [D.δ_pos],hx⟩
  rw [←D.seamPoint_of_le hi]
  exact ⟨D.seamChart.map_target hp,D.seamChart.right_inv hp⟩

/-- The seam chart on the end sheet. -/
theorem seamChart_tip {p : P} (lo : 0 ≤ p.1) (hi : p.1 < D.δ) (hx : ‖p.2‖ < 1) :
    Attachment.tip f h i (outerCollar D.H p) ∈ D.seamChart.source ∧
      D.seamChart (Attachment.tip f h i (outerCollar D.H p)) = p := by
  have hp : p ∈ D.seamChart.target := ⟨by linarith [D.δ_pos],hi,hx⟩
  have same : Attachment.seamPoint f h i D.F D.H p =
      Attachment.tip f h i (outerCollar D.H p) := by
    by_cases level : p.1 ≤ 0
    · rw [D.seamPoint_of_le level]
      exact D.sheets_agree (le_antisymm level lo) hx.le
    · exact D.seamPoint_of_gt level
  rw [←same]
  exact ⟨D.seamChart.map_target hp,D.seamChart.right_inv hp⟩

/-- Every point of the open face lies in the source of the seam chart, at
level zero over its own parameter. -/
theorem face_mem_source (x : RoundBall.Source m) (hx : ‖x.val‖ < 1) :
    Attachment.middle f h (f i x).val ∈ D.seamChart.source ∧
      D.seamChart (Attachment.middle f h (f i x).val) = (0,x.val) := by
  have eq : innerCollar D.F ((0:ℝ),x.val) = (f i x).val := by
    rw [←D.faceF x,innerCollar,add_zero,one_smul]
  have at_face := D.seamChart_middle (p := ((0:ℝ),x.val)) (by
    change -D.δ < 0
    linarith [D.δ_pos]) (le_refl _) hx
  rw [eq] at at_face
  exact at_face

/-- A seam neighborhood whose depth is at most the clearance of the holes
lies in the punctured attachment. -/
theorem source_subset_punctured {X : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ j, (X j).image ⊆ ball (0:V) (1-D.δ)) :
    D.seamChart.source ⊆ Attachment.punctured f h X := by
  have unit (j : Bool) : (X j).image ⊆ ball (0:V) 1 :=
    (inside j).trans (ball_subset_ball (by linarith [D.δ_pos]))
  intro q
  refine Quot.inductionOn q fun a ha => ?_
  have hpre : a ∈ D.pre := ha
  rcases a with v | ⟨j,v⟩
  · rw [←middle_eq_mk f h v.property]
    exact Attachment.middle_mem_punctured unit v.val
  · have big : 1 - D.δ < ‖v.val‖ := hpre.2.1
    rw [←tip_eq_mk f h j v.property]
    refine (Attachment.tip_mem_punctured_iff unit v.property).mpr fun hin => ?_
    have small := mem_ball_zero_iff.mp (inside j (interior_subset hin))
    linarith

end SeamData

/-! ### An orthogonal change of the face parameter -/

/-- A map of attachments which is the turn of the face parameter on both
collars, at levels up to the depth of the seam data, is the linear map
`seamTurn O` in the seam charts, on both sheets and on the face. -/
theorem seamChart_turn {f h g k : Bool → RoundBall.Source m → S} {i : Bool}
    (D : SeamData f h i) (D' : SeamData g k i) (hδ : D'.δ = D.δ) (O : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hε : 0 ≤ ε) {Φ : Attachment f h → Attachment g k}
    (germ : ∀ p : P, p.2 ∈ closedBall (0:E) (1+ε) →
      (-D.δ ≤ p.1 → p.1 ≤ 0 → Φ (Attachment.middle f h (innerCollar D.F p)) =
        Attachment.middle g k (innerCollar D'.F (seamTurn O p))) ∧
      (0 ≤ p.1 → p.1 ≤ D.δ → Φ (Attachment.tip f h i (outerCollar D.H p)) =
        Attachment.tip g k i (outerCollar D'.H (seamTurn O p)))) :
    (∀ p ∈ D.seamChart.target, seamTurn O p ∈ D'.seamChart.target ∧
      Φ (D.seamChart.symm p) = D'.seamChart.symm (seamTurn O p)) ∧
    (∀ q ∈ D.seamChart.source, Φ q ∈ D'.seamChart.source ∧
      D'.seamChart (Φ q) = seamTurn O (D.seamChart q)) := by
  have first : ∀ p ∈ D.seamChart.target, seamTurn O p ∈ D'.seamChart.target ∧
      Φ (D.seamChart.symm p) = D'.seamChart.symm (seamTurn O p) := by
    intro p hp
    obtain ⟨lo,hi,hx⟩ : -D.δ < p.1 ∧ p.1 < D.δ ∧ ‖p.2‖ < 1 := hp
    constructor
    · change -D'.δ < p.1 ∧ p.1 < D'.δ ∧ ‖O p.2‖ < 1
      rw [hδ,O.norm_map]
      exact ⟨lo,hi,hx⟩
    · exact Attachment.seamPoint_turn germ
        (mem_closedBall_zero_iff.mpr (by linarith)) lo.le hi.le
  refine ⟨first,fun q hq => ?_⟩
  obtain ⟨there,eq⟩ := first (D.seamChart q) (D.seamChart.map_source hq)
  rw [D.seamChart.left_inv hq] at eq
  rw [eq]
  exact ⟨D'.seamChart.map_target there,D'.seamChart.right_inv there⟩

end Ordinary

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.seamChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.isQuotientMap_restrict,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.seamChart_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.seamChart_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.face_mem_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.source_subset_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seamChart_turn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.SeamData.seamChart
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.seamChart_turn
