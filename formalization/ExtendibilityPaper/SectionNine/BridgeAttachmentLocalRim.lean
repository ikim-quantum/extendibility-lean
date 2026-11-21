import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhoodGluing
import ExtendibilityPaper.SectionNine.BridgeSlitRim

/-! A boundary chart of the three-disk attachment at the rim of a face.

Fix a face `i` of `Attachment f h` and charts `F`, `H` of the unit sphere
which restrict to the attaching maps `f i`, `h i` on the closed unit disk
and are defined on the open ball of radius `1 + ε`. A point of the middle
disk near the rim is `(1 - t) • F ((1 + s) • θ)` with `θ` on the unit sphere
of the parameter space, `|s| < ε` and `0 ≤ t < δ`. A point of the end is
`(1 - t) • H ((1 + s) • θ)`. The seam relation identifies the two points
exactly when `t = 0` and `s ≤ 0`. So `(θ,(s,t))`, read on its own sheet, is a
point of `S^(m-1) × Slit`, and `BridgeSlitRim.chart` turns the slit into a
closed half-plane.

`RimData.rimChart` is the resulting open partial homeomorphism from the
quotient `Attachment f h` to `S^(m-1) × Half`. Its source is the image in the
quotient of the two open collars. That set of representatives is open and
saturated, so the quotient map restricted to it is a quotient map, and the
forward map descends. The inverse is defined on the half-plane side by the
sign of the horizontal coordinate and is continuous across the seam.

A map of attachments which is the turn `(t,x) ↦ (t,O x)` of the face
parameter on both collars reads as `(θ,q) ↦ (O θ,q)` in two such charts. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim
  (Half Glue Slit plus minus foldPoint foldSlit unfoldSlit)

namespace LocalRim

/-! ### Radial projection to the unit sphere -/

section Direction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The direction of a nonzero vector. The origin is sent to `x₀`. -/
def unitDir (x₀ : sphere (0:X) 1) (x : X) : sphere (0:X) 1 := by
  classical
  exact if hx : x = 0 then x₀ else ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem unitDir_coe (x₀ : sphere (0:X) 1) {x : X} (hx : x ≠ 0) :
    (unitDir x₀ x).val = ‖x‖⁻¹ • x := by
  simp only [unitDir,hx,↓reduceDIte]

theorem norm_smul_unitDir (x₀ : sphere (0:X) 1) {x : X} (hx : x ≠ 0) :
    ‖x‖ • (unitDir x₀ x).val = x := by
  rw [unitDir_coe x₀ hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem unitDir_smul (x₀ θ : sphere (0:X) 1) {r : ℝ} (hr : 0 < r) :
    unitDir x₀ (r • θ.val) = θ := by
  have hn : ‖r • θ.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  have ne : r • θ.val ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hn
    exact hr.ne hn
  apply Subtype.ext
  rw [unitDir_coe x₀ ne,hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem unitDir_sphere (x₀ θ : sphere (0:X) 1) : unitDir x₀ θ.val = θ := by
  have eq := unitDir_smul x₀ θ one_pos
  rwa [one_smul] at eq

theorem continuousOn_unitDir (x₀ : sphere (0:X) 1) :
    ContinuousOn (unitDir x₀) {x : X | x ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun x : X => ‖x‖⁻¹ • x) ?_ (fun x hx => unitDir_coe x₀ hx)
  exact (continuousOn_id.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul continuousOn_id

end Direction

/-! ### The slit chart on its two sheets -/

/-- Both sheets of the slit lie over the same half-plane. -/
def slitRetract : Slit → Half :=
  Quot.lift (Sum.elim id id) (fun _ _ r => by cases r with | ray s hs => rfl)

theorem foldPoint_plus (p : Half) : foldPoint (plus p) = p := by
  have e := congrArg slitRetract (BridgeSlitRim.fold_unfold (Quot.mk Glue (Sum.inl p)))
  change slitRetract (foldSlit (plus p)) = p at e
  unfold BridgeSlitRim.foldSlit at e
  split_ifs at e
  · exact e
  · exact e

theorem foldPoint_minus (p : Half) : foldPoint (minus p) = p := by
  have e := congrArg slitRetract (BridgeSlitRim.fold_unfold (Quot.mk Glue (Sum.inr p)))
  change slitRetract (foldSlit (minus p)) = p at e
  unfold BridgeSlitRim.foldSlit at e
  split_ifs at e
  · exact e
  · exact e

theorem plus_foldPoint {q : Half} (hq : 0 ≤ q.1) : plus (foldPoint q) = q := by
  have e := BridgeSlitRim.unfold_foldSlit q
  simp only [BridgeSlitRim.foldSlit,hq,↓reduceIte] at e
  exact e

theorem minus_foldPoint {q : Half} (hq : ¬ 0 ≤ q.1) : minus (foldPoint q) = q := by
  have e := BridgeSlitRim.unfold_foldSlit q
  simp only [BridgeSlitRim.foldSlit,hq,↓reduceIte] at e
  exact e

/-- The vertical boundary ray of the half-plane is the glued ray of the slit. -/
theorem foldPoint_of_fst_eq_zero {q : Half} (hq : q.1 = 0) :
    (foldPoint q).1 ≤ 0 ∧ (foldPoint q).2.val = 0 := by
  constructor
  · change q.1^2 - q.2.val^2 ≤ 0
    rw [hq]
    nlinarith [sq_nonneg q.2.val]
  · change 2 * |q.1| * q.2.val = 0
    rw [hq,abs_zero,mul_zero,zero_mul]

theorem plus_eq_minus_of_nonpos (s : ℝ) (hs : s ≤ 0) :
    plus (s,⟨0,le_refl (0:ℝ)⟩) = minus (s,⟨0,le_refl (0:ℝ)⟩) :=
  congrArg unfoldSlit (Quot.sound (Glue.ray s hs))

theorem plus_fst_nonneg (p : Half) : 0 ≤ (plus p).1 := Real.sqrt_nonneg _

theorem minus_fst_nonpos (p : Half) : (minus p).1 ≤ 0 :=
  neg_nonpos.mpr (plus_fst_nonneg p)

theorem continuous_foldPoint : Continuous foldPoint := by
  unfold BridgeSlitRim.foldPoint
  fun_prop

theorem continuous_plus : Continuous plus :=
  BridgeSlitRim.continuous_unfoldSlit.comp (continuous_quot_mk.comp continuous_inl)

theorem continuous_minus : Continuous minus :=
  BridgeSlitRim.continuous_unfoldSlit.comp (continuous_quot_mk.comp continuous_inr)

/-- The window of normal coordinates on each sheet: `|s| < ε`, `t < δ`. -/
def window (ε δ : ℝ) : Set Half := {p | |p.1| < ε ∧ p.2.val < δ}

theorem isOpen_window (ε δ : ℝ) : IsOpen (window ε δ) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

/-! ### One sheet in polar coordinates around the rim -/

variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "T" => RoundBall.Boundary m
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- A point of the unit sphere. -/
def basePoint (d : ℕ) [NeZero d] : RoundBall.Boundary d :=
  ⟨EuclideanSpace.single 0 1,by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

/-- The open annulus of face parameters around the rim. -/
def annulus (m : ℕ) (ε : ℝ) : Set (Ambient m) := {x | 1-ε < ‖x‖ ∧ ‖x‖ < 1+ε}

omit [NeZero m] in
theorem isOpen_annulus (ε : ℝ) : IsOpen (annulus m ε) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [NeZero m] in
theorem annulus_subset_ball (ε : ℝ) : annulus m ε ⊆ ball (0:E) (1+ε) :=
  fun _ hx => mem_ball_zero_iff.mpr hx.2

omit [NeZero m] in
theorem polar_mem_annulus {ε δ : ℝ} (hε : ε < 1) (θ : T) {p : Half} (hp : p ∈ window ε δ) :
    ‖(1+p.1) • θ.val‖ = 1+p.1 ∧ (1+p.1) • θ.val ∈ annulus m ε := by
  have hs := abs_lt.mp hp.1
  have nx : ‖(1+p.1) • θ.val‖ = 1+p.1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  refine ⟨nx,?_⟩
  change 1-ε < ‖(1+p.1) • θ.val‖ ∧ ‖(1+p.1) • θ.val‖ < 1+ε
  rw [nx]
  constructor <;> linarith

/-- The face parameter of the radial projection of a vector. -/
def label (e : OpenPartialHomeomorph E S) (v : V) : E :=
  e.symm (unitDir (basePoint (m+1)) v)

/-- The depth of a point of the closed unit ball below its boundary. -/
def depth (v : RoundBall.Source (m+1)) : Set.Ici (0:ℝ) :=
  ⟨1 - ‖v.val‖,sub_nonneg.mpr (mem_closedBall_zero_iff.mp v.property)⟩

/-- Rim direction, signed distance from the rim in the face, and depth. -/
def sheetPoint (e : OpenPartialHomeomorph E S) (v : RoundBall.Source (m+1)) : T × Half :=
  (unitDir (basePoint m) (label e v.val),(‖label e v.val‖ - 1,depth v))

/-- The point of a sheet with the given rim direction and normal coordinates. -/
def sheetVec (e : OpenPartialHomeomorph E S) (θ : T) (p : Half) : V :=
  (1 - p.2.val) • (e ((1+p.1) • θ.val)).val

/-- The open collar of a ball over the annulus of a face chart. -/
def collar (e : OpenPartialHomeomorph E S) (ε δ : ℝ) : Set (RoundBall.Source (m+1)) :=
  {v | 1-δ < ‖v.val‖ ∧ unitDir (basePoint (m+1)) v.val ∈ e '' annulus m ε}

omit [NeZero m] in
theorem isOpen_collar (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hδ : δ ≤ 1)
    (sub : annulus m ε ⊆ e.source) : IsOpen (collar e ε δ) := by
  have dir : ContinuousOn (fun v : RoundBall.Source (m+1) => unitDir (basePoint (m+1)) v.val)
      {v | 1-δ < ‖v.val‖} :=
    (continuousOn_unitDir _).comp continuous_subtype_val.continuousOn (by
      intro v hv h0
      have lo : 1-δ < ‖v.val‖ := hv
      have zero : v.val = 0 := h0
      rw [zero,norm_zero] at lo
      linarith)
  exact dir.isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
    (e.isOpen_image_of_subset_source (isOpen_annulus ε) sub)

theorem collar_spec (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hε : ε < 1) (hδ : δ < 1)
    (sub : annulus m ε ⊆ e.source) {v : RoundBall.Source (m+1)} (hv : v ∈ collar e ε δ) :
    label e v.val ∈ annulus m ε ∧ (sheetPoint e v).2 ∈ window ε δ ∧
      sheetVec e (sheetPoint e v).1 (sheetPoint e v).2 = v.val := by
  obtain ⟨hn,x,xa,ex⟩ := hv
  have lab : label e v.val = x := by
    rw [label,←ex]
    exact e.left_inv (sub xa)
  have v1 : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
  have v0 : v.val ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hn
    linarith
  have x0 : x ≠ 0 := by
    intro h0
    have lo := xa.1
    rw [h0,norm_zero] at lo
    linarith
  refine ⟨lab ▸ xa,⟨?_,?_⟩,?_⟩
  · change |‖label e v.val‖ - 1| < ε
    rw [lab,abs_lt]
    exact ⟨by linarith [xa.1],by linarith [xa.2]⟩
  · change 1 - ‖v.val‖ < δ
    linarith
  · change (1 - (1 - ‖v.val‖)) • (e ((1 + (‖label e v.val‖ - 1)) •
      (unitDir (basePoint m) (label e v.val)).val)).val = v.val
    rw [lab,show 1 + (‖x‖ - 1) = ‖x‖ by ring,norm_smul_unitDir _ x0,ex,
      show 1 - (1 - ‖v.val‖) = ‖v.val‖ by ring,norm_smul_unitDir _ v0]

theorem sheetVec_spec (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hε : ε < 1) (hδ : δ < 1)
    (sub : annulus m ε ⊆ e.source) (θ : T) {p : Half} (hp : p ∈ window ε δ) :
    ∃ hv : sheetVec e θ p ∈ closedBall (0:V) 1,
      (⟨sheetVec e θ p,hv⟩ : RoundBall.Source (m+1)) ∈ collar e ε δ ∧
      sheetPoint e ⟨sheetVec e θ p,hv⟩ = (θ,p) := by
  obtain ⟨nx,xa⟩ := polar_mem_annulus (m := m) hε θ hp
  have hs := abs_lt.mp hp.1
  have ht : p.2.val < δ := hp.2
  have t0 : 0 ≤ p.2.val := p.2.property
  have nF : ‖(e ((1+p.1) • θ.val)).val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (e ((1+p.1) • θ.val)).property
  have nv : ‖sheetVec e θ p‖ = 1 - p.2.val := by
    rw [sheetVec,norm_smul,Real.norm_of_nonneg (by linarith),nF,mul_one]
  have dirv : unitDir (basePoint (m+1)) (sheetVec e θ p) = e ((1+p.1) • θ.val) :=
    unitDir_smul _ (e ((1+p.1) • θ.val)) (by linarith)
  have hv : sheetVec e θ p ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,nv]
    linarith
  have lab : label e (sheetVec e θ p) = (1+p.1) • θ.val := by
    rw [label,dirv]
    exact e.left_inv (sub xa)
  refine ⟨hv,⟨?_,?_⟩,?_⟩
  · change 1-δ < ‖sheetVec e θ p‖
    rw [nv]
    linarith
  · change unitDir (basePoint (m+1)) (sheetVec e θ p) ∈ e '' annulus m ε
    rw [dirv]
    exact mem_image_of_mem e xa
  · refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
    · change unitDir (basePoint m) (label e (sheetVec e θ p)) = θ
      rw [lab]
      exact unitDir_smul _ θ (by linarith)
    · change ‖label e (sheetVec e θ p)‖ - 1 = p.1
      rw [lab,nx]
      ring
    · change 1 - ‖sheetVec e θ p‖ = p.2.val
      rw [nv]
      ring

theorem continuousOn_sheetPoint (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hε : ε < 1)
    (hδ : δ < 1) (sub : annulus m ε ⊆ e.source) :
    ContinuousOn (sheetPoint e) (collar e ε δ) := by
  have dir : ContinuousOn (fun v : RoundBall.Source (m+1) => unitDir (basePoint (m+1)) v.val)
      (collar e ε δ) :=
    (continuousOn_unitDir _).comp continuous_subtype_val.continuousOn (by
      intro v hv h0
      have lo : 1-δ < ‖v.val‖ := hv.1
      have zero : v.val = 0 := h0
      rw [zero,norm_zero] at lo
      linarith)
  have lab : ContinuousOn (fun v : RoundBall.Source (m+1) => label e v.val) (collar e ε δ) :=
    e.continuousOn_symm.comp dir (by
      rintro v ⟨-,x,xa,ex⟩
      change unitDir (basePoint (m+1)) v.val ∈ e.target
      rw [←ex]
      exact e.map_source (sub xa))
  have ang : ContinuousOn
      (fun v : RoundBall.Source (m+1) => unitDir (basePoint m) (label e v.val))
      (collar e ε δ) :=
    (continuousOn_unitDir _).comp lab (by
      intro v hv h0
      have lo : 1-ε < ‖label e v.val‖ := (collar_spec e hε hδ sub hv).1.1
      have zero : label e v.val = 0 := h0
      rw [zero,norm_zero] at lo
      linarith)
  have dep : Continuous (depth (m := m)) :=
    (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).subtype_mk _
  exact ang.prodMk ((lab.norm.sub continuousOn_const).prodMk dep.continuousOn)

omit [NeZero m] in
set_option synthInstance.maxHeartbeats 400000 in
/-- A sheet is continuous in the rim direction and the half-plane coordinate. -/
theorem continuousOn_sheetVec (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hε : ε < 1)
    (sub : annulus m ε ⊆ e.source) :
    ContinuousOn (fun y : T × Half => sheetVec e y.1 (foldPoint y.2))
      {y | foldPoint y.2 ∈ window ε δ} := by
  have fold : Continuous (fun y : T × Half => foldPoint y.2) :=
    continuous_foldPoint.comp continuous_snd
  have inner : Continuous (fun y : T × Half => (1+(foldPoint y.2).1) • y.1.val) :=
    (continuous_const.add (continuous_fst.comp fold)).smul
      (continuous_subtype_val.comp continuous_fst)
  have lvl : Continuous (fun y : T × Half => 1 - (foldPoint y.2).2.val) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp fold))
  have face : ContinuousOn (fun y : T × Half => (e ((1+(foldPoint y.2).1) • y.1.val)).val)
      {y | foldPoint y.2 ∈ window ε δ} :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn.comp inner.continuousOn
      (fun y hy => sub (polar_mem_annulus hε y.1 hy).2))
  exact lvl.continuousOn.smul face

omit [NeZero m] in
theorem sheetVec_eq_innerCollar (e : OpenPartialHomeomorph E S) (θ : T) (p : Half) :
    sheetVec e θ p = innerCollar e (-p.2.val,(1+p.1) • θ.val) := by
  rw [sheetVec,innerCollar,sub_eq_add_neg]

omit [NeZero m] in
theorem sheetVec_eq_outerCollar (e : OpenPartialHomeomorph E S) (θ : T) (p : Half) :
    sheetVec e θ p = outerCollar e (p.2.val,(1+p.1) • θ.val) := rfl

/-! ### Faces in the collars -/

omit [NeZero m] in
theorem boundary_mem_collar (e : OpenPartialHomeomorph E S) {ε δ : ℝ} (hδ : 0 < δ) (n : S) :
    RoundBall.boundaryInclusion (m+1) n ∈ collar e ε δ ↔ n ∈ e '' annulus m ε := by
  have nn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  change 1-δ < ‖n.val‖ ∧ unitDir (basePoint (m+1)) n.val ∈ e '' annulus m ε ↔ _
  rw [unitDir_sphere,nn]
  exact ⟨fun hn => hn.2,fun hn => ⟨by linarith,hn⟩⟩

omit [NeZero m] in
theorem face_mem_image (e : OpenPartialHomeomorph E S) {ε : ℝ} (hε : 0 < ε)
    (sub : ball (0:E) (1+ε) ⊆ e.source) (x : RoundBall.Source m) :
    e x.val ∈ e '' annulus m ε ↔ x.val ∈ annulus m ε := by
  have xs : x.val ∈ e.source := sub (mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (mem_closedBall_zero_iff.mp x.property) (by linarith)))
  constructor
  · rintro ⟨y,ya,eq⟩
    have same := e.injOn (sub (annulus_subset_ball ε ya)) xs eq
    rwa [same] at ya
  · exact fun hx => mem_image_of_mem e hx

theorem sheetPoint_face (e : OpenPartialHomeomorph E S) {x : E} (xs : x ∈ e.source) :
    sheetPoint e (RoundBall.boundaryInclusion (m+1) (e x)) =
      (unitDir (basePoint m) x,(‖x‖ - 1,⟨0,le_refl (0:ℝ)⟩)) := by
  have lab : label e (e x).val = x := by
    rw [label,unitDir_sphere]
    exact e.left_inv xs
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
  · change unitDir (basePoint m) (label e (e x).val) = _
    rw [lab]
  · change ‖label e (e x).val‖ - 1 = _
    rw [lab]
  · change 1 - ‖(e x).val‖ = 0
    rw [mem_sphere_zero_iff_norm.mp (e x).property,sub_self]

omit [NeZero m] in
theorem middle_eq_mk (f h : Bool → RoundBall.Source m → S) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    Attachment.middle f h v = Quot.mk _ (Sum.inl ⟨v,hv⟩) := by
  unfold Attachment.middle
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]

omit [NeZero m] in
theorem tip_eq_mk (f h : Bool → RoundBall.Source m → S) (i : Bool) {v : V}
    (hv : v ∈ closedBall (0:V) 1) :
    Attachment.tip f h i v = Quot.mk _ (Sum.inr (i,⟨v,hv⟩)) := by
  unfold Attachment.tip
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]

omit [NeZero m] in
theorem continuousOn_middle (f h : Bool → RoundBall.Source m → S) :
    ContinuousOn (Attachment.middle f h) (closedBall (0:V) 1) :=
  (continuous_quot_mk.comp continuous_inl).comp_continuousOn
    (RoundBall.contMDiffOn_sourceRetraction (m+1)).continuousOn

omit [NeZero m] in
theorem continuousOn_tip (f h : Bool → RoundBall.Source m → S) (i : Bool) :
    ContinuousOn (Attachment.tip f h i) (closedBall (0:V) 1) :=
  (continuous_quot_mk.comp (continuous_inr.comp
    (continuous_const.prodMk continuous_id))).comp_continuousOn
    (RoundBall.contMDiffOn_sourceRetraction (m+1)).continuousOn

/-! ### The rim chart -/

/-- Charts of the sphere around the two sides of face `i`, on the open ball of
radius `1 + ε`, and a depth `δ`. The other face of the middle disk does not
meet the chart of the middle side. -/
structure RimData (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)) (i : Bool) where
  F : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1))
  H : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1))
  ε : ℝ
  δ : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < 1
  δ_pos : 0 < δ
  δ_lt : δ < 1
  sourceF : ball (0:Ambient m) (1+ε) ⊆ F.source
  sourceH : ball (0:Ambient m) (1+ε) ⊆ H.source
  faceF : ∀ x : RoundBall.Source m, F x.val = f i x
  faceH : ∀ x : RoundBall.Source m, H x.val = h i x
  apart : Disjoint (F '' ball (0:Ambient m) (1+ε)) (range (f (!i)))

namespace RimData
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {i : Bool}
variable (D : RimData f h i)

omit [NeZero m] in
theorem subF : annulus m D.ε ⊆ D.F.source := (annulus_subset_ball D.ε).trans D.sourceF

omit [NeZero m] in
theorem subH : annulus m D.ε ⊆ D.H.source := (annulus_subset_ball D.ε).trans D.sourceH

/-- The representatives over the rim neighborhood: the collar of the middle
disk over the chart `F`, and the collar of end `i` over the chart `H`. -/
def pre : Set (Disks m) :=
  {a | Sum.elim (fun v => v ∈ collar D.F D.ε D.δ)
    (fun q => q.1 = i ∧ q.2 ∈ collar D.H D.ε D.δ) a}

/-- The chart on representatives: the middle disk is the sheet `inl` of the
slit and the end is the sheet `inr`. -/
def preMap : Disks m → RoundBall.Boundary m × Half :=
  Sum.elim (fun v => ((sheetPoint D.F v).1,plus (sheetPoint D.F v).2))
    (fun q => ((sheetPoint D.H q.2).1,minus (sheetPoint D.H q.2).2))

omit [NeZero m] in
theorem isOpen_pre : IsOpen D.pre := by
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_collar D.F D.δ_lt.le D.subF
  · exact ((isOpen_discrete {i}).preimage continuous_fst).inter
      ((isOpen_collar D.H D.δ_lt.le D.subH).preimage continuous_snd)

theorem continuousOn_preMap : ContinuousOn D.preMap D.pre := by
  have cF := continuousOn_sheetPoint D.F D.ε_lt D.δ_lt D.subF
  have cH := continuousOn_sheetPoint D.H D.ε_lt D.δ_lt D.subH
  have left : ContinuousOn
      (fun v : RoundBall.Source (m+1) => ((sheetPoint D.F v).1,plus (sheetPoint D.F v).2))
      (collar D.F D.ε D.δ) := cF.fst.prodMk (continuous_plus.comp_continuousOn cF.snd)
  have right : ContinuousOn
      (fun v : RoundBall.Source (m+1) => ((sheetPoint D.H v).1,minus (sheetPoint D.H v).2))
      (collar D.H D.ε D.δ) := cH.fst.prodMk (continuous_minus.comp_continuousOn cH.snd)
  intro a ha
  apply ContinuousAt.continuousWithinAt
  rcases a with v | ⟨j,v⟩
  · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff (g := D.preMap)).mp
      (left.continuousAt ((isOpen_collar D.F D.δ_lt.le D.subF).mem_nhds ha))
  · have hv : v ∈ collar D.H D.ε D.δ := ha.2
    have at_v := right.continuousAt ((isOpen_collar D.H D.δ_lt.le D.subH).mem_nhds hv)
    exact (Topology.IsOpenEmbedding.inr.continuousAt_iff (g := D.preMap)).mp
      (ContinuousAt.comp (g := fun v : RoundBall.Source (m+1) =>
        ((sheetPoint D.H v).1,minus (sheetPoint D.H v).2)) (f := Prod.snd) (x := (j,v))
        at_v continuous_snd.continuousAt)

/-- At face `i` the two glued representatives lie over the rim neighborhood
together, and have the same chart value. -/
theorem seam_face (x : RoundBall.Source m) :
    (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x)) ∈ D.pre ↔
      Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x)) ∈ D.pre) ∧
    (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x)) ∈ D.pre →
      D.preMap (Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x))) =
        D.preMap (Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x)))) := by
  have x1 : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  have xb : x.val ∈ ball (0:E) (1+D.ε) := mem_ball_zero_iff.mpr (by linarith [D.ε_pos])
  have eF := D.faceF x
  have eH := D.faceH x
  have mF : Sum.inl (RoundBall.boundaryInclusion (m+1) (f i x)) ∈ D.pre ↔
      x.val ∈ annulus m D.ε := by
    change RoundBall.boundaryInclusion (m+1) (f i x) ∈ collar D.F D.ε D.δ ↔ _
    rw [boundary_mem_collar _ D.δ_pos,←eF,face_mem_image _ D.ε_pos D.sourceF]
  have mH : Sum.inr (i,RoundBall.boundaryInclusion (m+1) (h i x)) ∈ D.pre ↔
      x.val ∈ annulus m D.ε := by
    change (i = i ∧ RoundBall.boundaryInclusion (m+1) (h i x) ∈ collar D.H D.ε D.δ) ↔ _
    rw [boundary_mem_collar _ D.δ_pos,←eH,face_mem_image _ D.ε_pos D.sourceH]
    exact ⟨fun hx => hx.2,fun hx => ⟨rfl,hx⟩⟩
  refine ⟨mF.trans mH.symm,fun _ => ?_⟩
  change ((sheetPoint D.F (RoundBall.boundaryInclusion (m+1) (f i x))).1,
      plus (sheetPoint D.F (RoundBall.boundaryInclusion (m+1) (f i x))).2) =
    ((sheetPoint D.H (RoundBall.boundaryInclusion (m+1) (h i x))).1,
      minus (sheetPoint D.H (RoundBall.boundaryInclusion (m+1) (h i x))).2)
  rw [←eF,←eH,sheetPoint_face _ (D.sourceF xb),sheetPoint_face _ (D.sourceH xb)]
  exact Prod.ext rfl (plus_eq_minus_of_nonpos _ (by linarith))

omit [NeZero m] in
/-- The other face has no representative over the rim neighborhood. -/
theorem seam_other {j : Bool} (hj : j ≠ i) (x : RoundBall.Source m) :
    Sum.inl (RoundBall.boundaryInclusion (m+1) (f j x)) ∉ D.pre ∧
      Sum.inr (j,RoundBall.boundaryInclusion (m+1) (h j x)) ∉ D.pre := by
  have other : j = !i := Bool.eq_not_of_ne hj
  constructor
  · intro ha
    change RoundBall.boundaryInclusion (m+1) (f j x) ∈ collar D.F D.ε D.δ at ha
    rw [boundary_mem_collar _ D.δ_pos] at ha
    exact Set.disjoint_left.mp D.apart (image_mono (annulus_subset_ball D.ε) ha)
      ⟨x,by rw [other]⟩
  · exact fun hb => hj hb.1

/-- The set of representatives is saturated, and the chart on representatives
is constant on the classes it meets. -/
theorem seam_pre {a b : Disks m} (r : Seam f h a b) :
    (a ∈ D.pre ↔ b ∈ D.pre) ∧ (a ∈ D.pre → D.preMap a = D.preMap b) := by
  cases r with
  | glue j x =>
    by_cases hj : j = i
    · subst hj
      exact D.seam_face x
    · have no := D.seam_other hj x
      exact ⟨⟨fun ha => (no.1 ha).elim,fun hb => (no.2 hb).elim⟩,fun ha => (no.1 ha).elim⟩

/-- The rim neighborhood in the attachment. -/
def source : Set (Attachment f h) :=
  {q | Quot.lift (fun a => a ∈ D.pre) (fun _ _ r => propext (D.seam_pre r).1) q}

/-- The rim neighborhood is the image of the two collars, and no other
representative lies over it. -/
theorem preimage_source : Quot.mk (Seam f h) ⁻¹' D.source = D.pre := rfl

theorem isOpen_source : IsOpen D.source :=
  (isQuotientMap_quot_mk (r := Seam f h)).isOpen_preimage.mp D.isOpen_pre

/-- The topology of the rim neighborhood is the quotient topology of the two
collars. -/
theorem isQuotientMap_restrict :
    IsQuotientMap (D.source.restrictPreimage (Quot.mk (Seam f h))) :=
  (isQuotientMap_quot_mk (r := Seam f h)).restrictPreimage_isOpen D.isOpen_source

/-- A value outside the rim neighborhood. -/
def junk (m : ℕ) [NeZero m] : RoundBall.Boundary m × Half :=
  (basePoint m,(0,⟨0,le_refl (0:ℝ)⟩))

open Classical in
/-- The rim chart as a map of the attachment. -/
def toFun : Attachment f h → RoundBall.Boundary m × Half :=
  Quot.lift (fun a => if a ∈ D.pre then D.preMap a else junk m) (fun a b r => by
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
    (if a ∈ D.pre then D.preMap a else junk m) = D.preMap a)

/-- The half-plane window of the chart. -/
def target : Set (RoundBall.Boundary m × Half) := {y | foldPoint y.2 ∈ window D.ε D.δ}

omit [NeZero m] in
theorem isOpen_target : IsOpen D.target :=
  (isOpen_window D.ε D.δ).preimage (continuous_foldPoint.comp continuous_snd)

/-- The inverse chart. The sign of the horizontal coordinate selects the
sheet. -/
def invFun (y : RoundBall.Boundary m × Half) : Attachment f h :=
  if 0 ≤ y.2.1 then Attachment.middle f h (sheetVec D.F y.1 (foldPoint y.2))
  else Attachment.tip f h i (sheetVec D.H y.1 (foldPoint y.2))

omit [NeZero m] in
theorem invFun_of_nonneg {y : T × Half} (hy : 0 ≤ y.2.1) :
    D.invFun y = Attachment.middle f h (sheetVec D.F y.1 (foldPoint y.2)) := by
  simp only [invFun,hy,↓reduceIte]

omit [NeZero m] in
theorem invFun_of_neg {y : T × Half} (hy : ¬ 0 ≤ y.2.1) :
    D.invFun y = Attachment.tip f h i (sheetVec D.H y.1 (foldPoint y.2)) := by
  simp only [invFun,hy,↓reduceIte]

omit [NeZero m] in
/-- On the glued ray both sheets give the same point of the attachment. -/
theorem middle_sheetVec_eq_tip (θ : T) {p : Half} (hp : p ∈ window D.ε D.δ) (hs : p.1 ≤ 0)
    (ht : p.2.val = 0) :
    Attachment.middle f h (sheetVec D.F θ p) = Attachment.tip f h i (sheetVec D.H θ p) := by
  obtain ⟨nx,-⟩ := polar_mem_annulus (m := m) D.ε_lt θ hp
  let x : RoundBall.Source m := ⟨(1+p.1) • θ.val,mem_closedBall_zero_iff.mpr (by
    rw [nx]
    linarith)⟩
  have eF : sheetVec D.F θ p = (f i x).val := by
    rw [←D.faceF x,sheetVec,ht,sub_zero,one_smul]
  have eH : sheetVec D.H θ p = (h i x).val := by
    rw [←D.faceH x,sheetVec,ht,sub_zero,one_smul]
  rw [eF,eH]
  exact Attachment.middle_face f h i x

/-- Each point of the half-plane window has a representative in a collar. -/
theorem invFun_spec {y : T × Half} (hy : y ∈ D.target) :
    ∃ a ∈ D.pre, D.invFun y = Quot.mk _ a ∧ D.preMap a = y := by
  by_cases s : 0 ≤ y.2.1
  · obtain ⟨hv,hc,sp⟩ := sheetVec_spec D.F D.ε_lt D.δ_lt D.subF y.1 hy
    refine ⟨Sum.inl ⟨_,hv⟩,hc,?_,?_⟩
    · rw [D.invFun_of_nonneg s]
      exact middle_eq_mk f h hv
    · change ((sheetPoint D.F ⟨_,hv⟩).1,plus (sheetPoint D.F ⟨_,hv⟩).2) = y
      rw [sp]
      exact Prod.ext rfl (plus_foldPoint s)
  · obtain ⟨hv,hc,sp⟩ := sheetVec_spec D.H D.ε_lt D.δ_lt D.subH y.1 hy
    refine ⟨Sum.inr (i,⟨_,hv⟩),⟨rfl,hc⟩,?_,?_⟩
    · rw [D.invFun_of_neg s]
      exact tip_eq_mk f h i hv
    · change ((sheetPoint D.H ⟨_,hv⟩).1,minus (sheetPoint D.H ⟨_,hv⟩).2) = y
      rw [sp]
      exact Prod.ext rfl (minus_foldPoint s)

theorem preMap_mem_target {a : Disks m} (ha : a ∈ D.pre) : D.preMap a ∈ D.target := by
  rcases a with v | ⟨j,v⟩
  · change foldPoint (plus (sheetPoint D.F v).2) ∈ window D.ε D.δ
    rw [foldPoint_plus]
    exact (collar_spec D.F D.ε_lt D.δ_lt D.subF ha).2.1
  · change foldPoint (minus (sheetPoint D.H v).2) ∈ window D.ε D.δ
    rw [foldPoint_minus]
    exact (collar_spec D.H D.ε_lt D.δ_lt D.subH ha.2).2.1

theorem invFun_preMap {a : Disks m} (ha : a ∈ D.pre) : D.invFun (D.preMap a) = Quot.mk _ a := by
  rcases a with v | ⟨j,v⟩
  · obtain ⟨-,-,back⟩ := collar_spec D.F D.ε_lt D.δ_lt D.subF ha
    have sign : 0 ≤ (D.preMap (Sum.inl v)).2.1 := plus_fst_nonneg _
    rw [D.invFun_of_nonneg sign]
    change Attachment.middle f h (sheetVec D.F (sheetPoint D.F v).1
      (foldPoint (plus (sheetPoint D.F v).2))) = _
    rw [foldPoint_plus,back]
    exact congrArg (fun w => Quot.mk _ (Sum.inl w)) (RoundBall.sourceRetraction_coe (m+1) v)
  · obtain ⟨rfl,hv⟩ := ha
    obtain ⟨-,win,back⟩ := collar_spec D.H D.ε_lt D.δ_lt D.subH hv
    have last : Attachment.tip f h j (sheetVec D.H (sheetPoint D.H v).1 (sheetPoint D.H v).2) =
        Quot.mk _ (Sum.inr (j,v)) := by
      rw [back]
      exact congrArg (fun w => Quot.mk _ (Sum.inr (j,w)))
        (RoundBall.sourceRetraction_coe (m+1) v)
    by_cases sign : 0 ≤ (D.preMap (Sum.inr (j,v))).2.1
    · have zero : (minus (sheetPoint D.H v).2).1 = 0 :=
        le_antisymm (minus_fst_nonpos _) sign
      have ray := foldPoint_of_fst_eq_zero zero
      rw [foldPoint_minus] at ray
      rw [D.invFun_of_nonneg sign]
      change Attachment.middle f h (sheetVec D.F (sheetPoint D.H v).1
        (foldPoint (minus (sheetPoint D.H v).2))) = _
      rw [foldPoint_minus,D.middle_sheetVec_eq_tip _ win ray.1 ray.2]
      exact last
    · rw [D.invFun_of_neg sign]
      change Attachment.tip f h j (sheetVec D.H (sheetPoint D.H v).1
        (foldPoint (minus (sheetPoint D.H v).2))) = _
      rw [foldPoint_minus]
      exact last

theorem continuousOn_invFun : ContinuousOn D.invFun D.target := by
  have vecF : ContinuousOn (fun y : T × Half => sheetVec D.F y.1 (foldPoint y.2)) D.target :=
    continuousOn_sheetVec (δ := D.δ) D.F D.ε_lt D.subF
  have vecH : ContinuousOn (fun y : T × Half => sheetVec D.H y.1 (foldPoint y.2)) D.target :=
    continuousOn_sheetVec (δ := D.δ) D.H D.ε_lt D.subH
  have mid : ContinuousOn
      (fun y : T × Half => Attachment.middle f h (sheetVec D.F y.1 (foldPoint y.2))) D.target :=
    ContinuousOn.comp (g := Attachment.middle f h)
      (f := fun y : T × Half => sheetVec D.F y.1 (foldPoint y.2)) (s := D.target)
      (t := closedBall (0:V) 1) (continuousOn_middle f h) vecF (fun y hy => by
      obtain ⟨hv,-,-⟩ := sheetVec_spec D.F D.ε_lt D.δ_lt D.subF y.1 hy
      exact hv)
  have tip : ContinuousOn
      (fun y : T × Half => Attachment.tip f h i (sheetVec D.H y.1 (foldPoint y.2))) D.target :=
    ContinuousOn.comp (g := Attachment.tip f h i)
      (f := fun y : T × Half => sheetVec D.H y.1 (foldPoint y.2)) (s := D.target)
      (t := closedBall (0:V) 1) (continuousOn_tip f h i) vecH (fun y hy => by
      obtain ⟨hv,-,-⟩ := sheetVec_spec D.H D.ε_lt D.δ_lt D.subH y.1 hy
      exact hv)
  change ContinuousOn (fun y : T × Half =>
    if 0 ≤ y.2.1 then Attachment.middle f h (sheetVec D.F y.1 (foldPoint y.2))
    else Attachment.tip f h i (sheetVec D.H y.1 (foldPoint y.2))) D.target
  refine ContinuousOn.if (p := fun y : T × Half => 0 ≤ y.2.1) ?_
    (mid.mono inter_subset_left) (tip.mono inter_subset_left)
  rintro y ⟨hy,front⟩
  have zero : (0:ℝ) = y.2.1 :=
    frontier_le_subset_eq continuous_const (continuous_fst.comp continuous_snd) front
  have ray := foldPoint_of_fst_eq_zero zero.symm
  exact D.middle_sheetVec_eq_tip y.1 hy ray.1 ray.2

/-- The boundary chart of the attachment at the rim of face `i`. -/
def rimChart : OpenPartialHomeomorph (Attachment f h) (RoundBall.Boundary m × Half) where
  toFun := D.toFun
  invFun := D.invFun
  source := D.source
  target := D.target
  map_source' q := Quot.inductionOn q fun a ha => by
    rw [D.toFun_mk ha]
    exact D.preMap_mem_target ha
  map_target' y hy := by
    obtain ⟨a,ha,eq,-⟩ := D.invFun_spec hy
    rw [eq]
    exact ha
  left_inv' q := Quot.inductionOn q fun a ha => by
    rw [D.toFun_mk ha]
    exact D.invFun_preMap ha
  right_inv' y hy := by
    obtain ⟨a,ha,eq,val⟩ := D.invFun_spec hy
    rw [eq,D.toFun_mk ha]
    exact val
  open_source := D.isOpen_source
  open_target := D.isOpen_target
  continuousOn_toFun :=
    ((isQuotientMap_quot_mk (r := Seam f h)).continuousOn_isOpen_iff D.isOpen_source).mpr
      (D.continuousOn_preMap.congr fun _ ha => D.toFun_mk ha)
  continuousOn_invFun := D.continuousOn_invFun

/-- The chart on the middle sheet: the product of the rim direction with the
slit chart of the sheet `inl`. -/
theorem rimChart_middle (θ : T) {p : Half} (hp : p ∈ window D.ε D.δ) :
    Attachment.middle f h (sheetVec D.F θ p) ∈ D.rimChart.source ∧
      D.rimChart (Attachment.middle f h (sheetVec D.F θ p)) =
        (θ,BridgeSlitRim.chart (Quot.mk Glue (Sum.inl p))) := by
  obtain ⟨hv,hc,sp⟩ := sheetVec_spec D.F D.ε_lt D.δ_lt D.subF θ hp
  rw [middle_eq_mk f h hv]
  refine ⟨hc,?_⟩
  change D.toFun (Quot.mk _ (Sum.inl ⟨_,hv⟩)) = _
  rw [D.toFun_mk (a := Sum.inl ⟨_,hv⟩) hc]
  change ((sheetPoint D.F ⟨_,hv⟩).1,plus (sheetPoint D.F ⟨_,hv⟩).2) = _
  rw [sp]
  rfl

/-- The chart on the end sheet: the product of the rim direction with the
slit chart of the sheet `inr`. -/
theorem rimChart_tip (θ : T) {p : Half} (hp : p ∈ window D.ε D.δ) :
    Attachment.tip f h i (sheetVec D.H θ p) ∈ D.rimChart.source ∧
      D.rimChart (Attachment.tip f h i (sheetVec D.H θ p)) =
        (θ,BridgeSlitRim.chart (Quot.mk Glue (Sum.inr p))) := by
  obtain ⟨hv,hc,sp⟩ := sheetVec_spec D.H D.ε_lt D.δ_lt D.subH θ hp
  rw [tip_eq_mk f h i hv]
  refine ⟨⟨rfl,hc⟩,?_⟩
  change D.toFun (Quot.mk _ (Sum.inr (i,⟨_,hv⟩))) = _
  rw [D.toFun_mk (a := Sum.inr (i,⟨_,hv⟩)) ⟨rfl,hc⟩]
  change ((sheetPoint D.H ⟨_,hv⟩).1,minus (sheetPoint D.H ⟨_,hv⟩).2) = _
  rw [sp]
  rfl

/-- Every point of the closed face within `ε` of the rim, the rim included,
lies in the source of the chart. -/
theorem face_mem_source (x : RoundBall.Source m) (hx : 1 - D.ε < ‖x.val‖) :
    Attachment.middle f h (f i x).val ∈ D.rimChart.source := by
  have x1 : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  have xa : x.val ∈ annulus m D.ε := ⟨hx,by linarith [D.ε_pos]⟩
  have hv : (f i x).val ∈ closedBall (0:V) 1 := sphere_subset_closedBall (f i x).property
  rw [middle_eq_mk f h hv]
  change RoundBall.boundaryInclusion (m+1) (f i x) ∈ collar D.F D.ε D.δ
  rw [boundary_mem_collar _ D.δ_pos,←D.faceF x]
  exact mem_image_of_mem D.F xa

end RimData

/-! ### An orthogonal change of the face parameter -/

/-- The action of a linear isometry on the unit sphere. -/
def turn (O : Ambient m ≃ₗᵢ[ℝ] Ambient m) (θ : RoundBall.Boundary m) : RoundBall.Boundary m :=
  ⟨O θ.val,by
    rw [mem_sphere_zero_iff_norm,O.norm_map]
    exact mem_sphere_zero_iff_norm.mp θ.property⟩

omit [NeZero m] in
theorem continuous_turn (O : E ≃ₗᵢ[ℝ] E) : Continuous (turn O) :=
  (O.continuous.comp continuous_subtype_val).subtype_mk _

/-- A map of attachments which is the turn of the face parameter on the
collars of both sheets is the turn of the rim direction in the rim charts.
The normal half-plane coordinate is unchanged, at the rim as well. -/
theorem rimChart_turn {f h g k : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) (D' : RimData g k i) (hε : D'.ε = D.ε) (hδ : D'.δ = D.δ)
    (quarter : D.δ ≤ 1/4) (O : E ≃ₗᵢ[ℝ] E) {Φ : Attachment f h → Attachment g k}
    (middle : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → -1/4 ≤ p.1 → p.1 ≤ 0 →
      Φ (Attachment.middle f h (innerCollar D.F p)) =
        Attachment.middle g k (innerCollar D'.F (seamTurn O p)))
    (tip : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → 0 ≤ p.1 → p.1 ≤ 1/4 →
      Φ (Attachment.tip f h i (outerCollar D.H p)) =
        Attachment.tip g k i (outerCollar D'.H (seamTurn O p))) :
    (∀ y ∈ D.rimChart.target, (turn O y.1,y.2) ∈ D'.rimChart.target ∧
      Φ (D.rimChart.symm y) = D'.rimChart.symm (turn O y.1,y.2)) ∧
    (∀ q ∈ D.rimChart.source, Φ q ∈ D'.rimChart.source ∧
      D'.rimChart (Φ q) = (turn O (D.rimChart q).1,(D.rimChart q).2)) := by
  have same : D'.rimChart.target = {y | foldPoint y.2 ∈ window D.ε D.δ} := by
    change {y : T × Half | foldPoint y.2 ∈ window D'.ε D'.δ} = _
    rw [hε,hδ]
  have first : ∀ y ∈ D.rimChart.target, (turn O y.1,y.2) ∈ D'.rimChart.target ∧
      Φ (D.rimChart.symm y) = D'.rimChart.symm (turn O y.1,y.2) := by
    intro y hy
    have win : foldPoint y.2 ∈ window D.ε D.δ := hy
    have lvl : (foldPoint y.2).2.val < D.δ := win.2
    have lvl0 : 0 ≤ (foldPoint y.2).2.val := (foldPoint y.2).2.property
    have inb : (1+(foldPoint y.2).1) • y.1.val ∈ ball (0:E) (1+D.ε) :=
      annulus_subset_ball D.ε (polar_mem_annulus D.ε_lt y.1 win).2
    have lin : O ((1+(foldPoint y.2).1) • y.1.val) = (1+(foldPoint y.2).1) • (turn O y.1).val :=
      map_smul O _ _
    refine ⟨by rw [same]; exact win,?_⟩
    change Φ (D.invFun y) = D'.invFun (turn O y.1,y.2)
    by_cases s : 0 ≤ y.2.1
    · rw [D.invFun_of_nonneg s,D'.invFun_of_nonneg (y := (turn O y.1,y.2)) s,
        sheetVec_eq_innerCollar,sheetVec_eq_innerCollar,
        middle (-(foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) inb (by change -1/4 ≤ -(foldPoint y.2).2.val; linarith)
          (by change -(foldPoint y.2).2.val ≤ 0; linarith)]
      change _ = Attachment.middle g k (innerCollar D'.F
        (-(foldPoint y.2).2.val,(1+(foldPoint y.2).1) • (turn O y.1).val))
      rw [←lin]
      rfl
    · rw [D.invFun_of_neg s,D'.invFun_of_neg (y := (turn O y.1,y.2)) s,
        sheetVec_eq_outerCollar,sheetVec_eq_outerCollar,
        tip ((foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) inb lvl0 (by change (foldPoint y.2).2.val ≤ 1/4; linarith)]
      change _ = Attachment.tip g k i (outerCollar D'.H
        ((foldPoint y.2).2.val,(1+(foldPoint y.2).1) • (turn O y.1).val))
      rw [←lin]
      rfl
  refine ⟨first,fun q hq => ?_⟩
  obtain ⟨there,eq⟩ := first (D.rimChart q) (D.rimChart.map_source hq)
  rw [D.rimChart.left_inv hq] at eq
  rw [eq]
  exact ⟨D'.rimChart.map_target there,D'.rimChart.right_inv there⟩

end LocalRim

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.rimChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.isQuotientMap_restrict,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.rimChart_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.rimChart_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.face_mem_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rimChart_turn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.rimChart
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rimChart_turn
