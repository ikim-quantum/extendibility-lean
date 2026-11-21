import ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
import ExtendibilityPaper.SectionNine.BridgeReferenceCollarCalibrationRim

/-! The two wedges of a transverse material cut, parametrized by the two
sheets of a slit.

After the wedge chart of `exists_wedge_chart` the material near a point of
the new rim is the half space `z ≤ 0` of `H × ℝ`, cut by the hyperplane
`z = ℓ (w - v₁)`. The tube is the wedge `ℓ (w - v₁) ≤ z ≤ 0` and the end is
the wedge `z ≤ min 0 (ℓ (w - v₁))`.

Two linear coordinates read a point of the half space in a closed half
plane: `acrossCoord = z - ℓ (w - v₁)` and `depthCoord = -z`. The material is
`depthCoord ≥ 0`, the tube is `acrossCoord ≥ 0`, the end is `acrossCoord ≤ 0`
and the cut is `acrossCoord = 0`. With the point `rimBase` of the rim
hyperplane they are linear coordinates of `H × ℝ`, and `wedgePoint` is the
inverse. These are the coordinates of one physical half plane.

Each wedge is the image of a whole closed half plane of sheet coordinates
under a square root: `tubeParam b p = wedgePoint b (plus p)` and
`endParam b p = wedgePoint b (minus p)`. The inverse of both is the square
`sheetCoord`, which is a polynomial in the linear coordinates. So the
direction is: the square maps the one physical half plane onto either sheet
and is smooth with vanishing differential at the rim, and the
parametrization of a wedge by its sheet is a square root, continuous at the
rim and not differentiable there.

The two parametrizations agree exactly on the closed negative boundary ray
of the sheets, where both give the cut. A point of the tube and a point of
the end coincide only in this way. This is the gluing of the slit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half plus minus foldPoint)
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### Linear coordinates of the half space -/

/-- The coordinate across the cut: nonnegative on the tube, nonpositive on
the end. -/
def acrossCoord (ℓ : H →L[ℝ] ℝ) (v₁ : H) (z : H × ℝ) : ℝ := z.2 - ℓ (z.1 - v₁)

/-- The depth below the free boundary: nonnegative on the material. -/
def depthCoord (z : H × ℝ) : ℝ := -z.2

/-- The point of the rim hyperplane under a point of the half space. -/
def rimBase (ℓ : H →L[ℝ] ℝ) (e v₁ : H) (z : H × ℝ) : H := z.1 - ℓ (z.1 - v₁) • e

/-- The point of the half space over the rim point `b` with the half plane
coordinates `q`. -/
def wedgePoint (e : H) (b : H) (q : Half) : H × ℝ := (b - (q.1 + q.2.val) • e,-q.2.val)

variable {ℓ : H →L[ℝ] ℝ} {e v₁ : H}

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem mem_material_iff (z : H × ℝ) : z ∈ (material : Set (H × ℝ)) ↔ 0 ≤ depthCoord z := by
  change z.2 ≤ 0 ↔ 0 ≤ -z.2
  constructor <;> intro h <;> linarith

theorem mem_recutTube_iff (z : H × ℝ) :
    z ∈ recutTube (fun w => ℓ (w - v₁)) ↔ 0 ≤ acrossCoord ℓ v₁ z ∧ 0 ≤ depthCoord z := by
  change (ℓ (z.1 - v₁) ≤ z.2 ∧ z.2 ≤ 0) ↔ 0 ≤ z.2 - ℓ (z.1 - v₁) ∧ 0 ≤ -z.2
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem mem_recutEnd_iff (z : H × ℝ) :
    z ∈ recutEnd (fun w => ℓ (w - v₁)) ↔ acrossCoord ℓ v₁ z ≤ 0 ∧ 0 ≤ depthCoord z := by
  change (z.2 ≤ 0 ∧ z.2 ≤ ℓ (z.1 - v₁)) ↔ z.2 - ℓ (z.1 - v₁) ≤ 0 ∧ 0 ≤ -z.2
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem mem_recutFace_iff (z : H × ℝ) :
    z ∈ recutFace (fun w => ℓ (w - v₁)) ↔ acrossCoord ℓ v₁ z = 0 ∧ 0 ≤ depthCoord z := by
  change (z.2 = ℓ (z.1 - v₁) ∧ z.2 ≤ 0) ↔ z.2 - ℓ (z.1 - v₁) = 0 ∧ 0 ≤ -z.2
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem depthCoord_wedgePoint (b : H) (q : Half) : depthCoord (wedgePoint e b q) = q.2.val :=
  neg_neg _

theorem acrossCoord_wedgePoint (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (q : Half) :
    acrossCoord ℓ v₁ (wedgePoint e b q) = q.1 := by
  have split : b - (q.1 + q.2.val) • e - v₁ = (b - v₁) - (q.1 + q.2.val) • e := by abel
  change -q.2.val - ℓ (b - (q.1 + q.2.val) • e - v₁) = q.1
  rw [split,map_sub,map_smul,he,hb,smul_eq_mul]
  ring

theorem rimBase_wedgePoint (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (q : Half) :
    rimBase ℓ e v₁ (wedgePoint e b q) = b := by
  have split : b - (q.1 + q.2.val) • e - v₁ = (b - v₁) - (q.1 + q.2.val) • e := by abel
  change b - (q.1 + q.2.val) • e - ℓ (b - (q.1 + q.2.val) • e - v₁) • e = b
  rw [split,map_sub,map_smul,he,hb,smul_eq_mul]
  module

theorem rimBase_mem (he : ℓ e = 1) (z : H × ℝ) : ℓ (rimBase ℓ e v₁ z - v₁) = 0 := by
  have split : z.1 - ℓ (z.1 - v₁) • e - v₁ = (z.1 - v₁) - ℓ (z.1 - v₁) • e := by abel
  change ℓ (z.1 - ℓ (z.1 - v₁) • e - v₁) = 0
  rw [split,map_sub,map_smul,he,smul_eq_mul]
  ring

/-- The half plane coordinates of a point of the material. -/
def halfCoord (ℓ : H →L[ℝ] ℝ) (v₁ : H) (z : H × ℝ) (hz : z ∈ (material : Set (H × ℝ))) : Half :=
  (acrossCoord ℓ v₁ z,⟨depthCoord z,(mem_material_iff z).mp hz⟩)

/-- The linear coordinates and `wedgePoint` are inverse to each other on the
material. -/
theorem wedgePoint_halfCoord (z : H × ℝ) (hz : z ∈ (material : Set (H × ℝ))) :
    wedgePoint e (rimBase ℓ e v₁ z) (halfCoord ℓ v₁ z hz) = z := by
  apply Prod.ext
  · change z.1 - ℓ (z.1 - v₁) • e - (z.2 - ℓ (z.1 - v₁) + -z.2) • e = z.1
    module
  · exact neg_neg _

theorem halfCoord_wedgePoint (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (q : Half)
    (hz : wedgePoint e b q ∈ (material : Set (H × ℝ))) :
    halfCoord ℓ v₁ (wedgePoint e b q) hz = q :=
  Prod.ext (acrossCoord_wedgePoint he hb q) (Subtype.ext (depthCoord_wedgePoint b q))

theorem wedgePoint_mem_material (b : H) (q : Half) :
    wedgePoint e b q ∈ (material : Set (H × ℝ)) := by
  rw [mem_material_iff,depthCoord_wedgePoint]
  exact q.2.property

theorem continuous_wedgePoint (e : H) :
    Continuous (fun x : H × Half => wedgePoint e x.1 x.2) := by
  unfold wedgePoint
  fun_prop

/-! ### The two sheets -/

/-- The sheet coordinates of a point of the material: the square of its
half plane coordinates. -/
def sheetCoord (ℓ : H →L[ℝ] ℝ) (v₁ : H) (z : H × ℝ) (hz : z ∈ (material : Set (H × ℝ))) : Half :=
  foldPoint (halfCoord ℓ v₁ z hz)

/-- The sheet coordinates are a polynomial in the linear coordinates. -/
theorem sheetCoord_val (z : H × ℝ) (hz : z ∈ (material : Set (H × ℝ))) :
    ((sheetCoord ℓ v₁ z hz).1,(sheetCoord ℓ v₁ z hz).2.val) =
      (acrossCoord ℓ v₁ z^2 - depthCoord z^2,2 * |acrossCoord ℓ v₁ z| * depthCoord z) := rfl

/-- The parametrization of the tube wedge by its sheet. -/
def tubeParam (e : H) (b : H) (p : Half) : H × ℝ := wedgePoint e b (plus p)

/-- The parametrization of the end wedge by its sheet. -/
def endParam (e : H) (b : H) (p : Half) : H × ℝ := wedgePoint e b (minus p)

theorem continuous_tubeParam (e : H) :
    Continuous (fun x : H × Half => tubeParam e x.1 x.2) :=
  (continuous_wedgePoint e).comp (continuous_fst.prodMk (continuous_plus.comp continuous_snd))

theorem continuous_endParam (e : H) :
    Continuous (fun x : H × Half => endParam e x.1 x.2) :=
  (continuous_wedgePoint e).comp (continuous_fst.prodMk (continuous_minus.comp continuous_snd))

/-- The sheet of the tube is mapped into the tube wedge. -/
theorem tubeParam_mem (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (p : Half) :
    tubeParam e b p ∈ recutTube (fun w => ℓ (w - v₁)) := by
  rw [mem_recutTube_iff,tubeParam,acrossCoord_wedgePoint he hb,depthCoord_wedgePoint]
  exact ⟨plus_fst_nonneg p,(plus p).2.property⟩

/-- The sheet of the end is mapped into the end wedge. -/
theorem endParam_mem (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (p : Half) :
    endParam e b p ∈ recutEnd (fun w => ℓ (w - v₁)) := by
  rw [mem_recutEnd_iff,endParam,acrossCoord_wedgePoint he hb,depthCoord_wedgePoint]
  exact ⟨minus_fst_nonpos p,(minus p).2.property⟩

theorem minus_foldPoint_of_nonpos {q : Half} (hq : q.1 ≤ 0) : minus (foldPoint q) = q := by
  by_cases h : 0 ≤ q.1
  · have zero : q.1 = 0 := le_antisymm hq h
    obtain ⟨neg,flat⟩ := foldPoint_of_fst_eq_zero zero
    have shape : foldPoint q = ((foldPoint q).1,⟨0,le_refl (0:ℝ)⟩) :=
      Prod.ext rfl (Subtype.ext flat)
    rw [shape,←plus_eq_minus_of_nonpos _ neg,←shape]
    exact plus_foldPoint h
  · exact minus_foldPoint h

/-- The sheet coordinates invert the parametrization of the tube. -/
theorem sheetCoord_tubeParam (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (p : Half) :
    sheetCoord ℓ v₁ (tubeParam e b p) (wedgePoint_mem_material b _) = p := by
  change foldPoint (halfCoord ℓ v₁ (wedgePoint e b (plus p)) _) = p
  rw [halfCoord_wedgePoint he hb]
  exact foldPoint_plus p

/-- The sheet coordinates invert the parametrization of the end. -/
theorem sheetCoord_endParam (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) (p : Half) :
    sheetCoord ℓ v₁ (endParam e b p) (wedgePoint_mem_material b _) = p := by
  change foldPoint (halfCoord ℓ v₁ (wedgePoint e b (minus p)) _) = p
  rw [halfCoord_wedgePoint he hb]
  exact foldPoint_minus p

/-- Every point of the tube wedge is the image of its sheet coordinates
over its rim point. -/
theorem tubeParam_sheetCoord {z : H × ℝ} (hz : z ∈ recutTube (fun w => ℓ (w - v₁))) :
    tubeParam e (rimBase ℓ e v₁ z) (sheetCoord ℓ v₁ z hz.2) = z := by
  have across := ((mem_recutTube_iff z).mp hz).1
  rw [tubeParam,sheetCoord,plus_foldPoint (q:=halfCoord ℓ v₁ z hz.2) across]
  exact wedgePoint_halfCoord z hz.2

/-- Every point of the end wedge is the image of its sheet coordinates
over its rim point. -/
theorem endParam_sheetCoord {z : H × ℝ} (hz : z ∈ recutEnd (fun w => ℓ (w - v₁))) :
    endParam e (rimBase ℓ e v₁ z) (sheetCoord ℓ v₁ z hz.1) = z := by
  have across := ((mem_recutEnd_iff z).mp hz).1
  rw [endParam,sheetCoord,minus_foldPoint_of_nonpos (q:=halfCoord ℓ v₁ z hz.1) across]
  exact wedgePoint_halfCoord z hz.1

/-- The image of the sheet of the tube over the rim hyperplane is the whole
tube wedge. -/
theorem tubeParam_image (he : ℓ e = 1) :
    (fun x : H × Half => tubeParam e x.1 x.2) '' {x | ℓ (x.1 - v₁) = 0} =
      recutTube (fun w => ℓ (w - v₁)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact tubeParam_mem he hx x.2
  · intro z hz
    exact ⟨(rimBase ℓ e v₁ z,sheetCoord ℓ v₁ z hz.2),rimBase_mem he z,tubeParam_sheetCoord hz⟩

/-- The image of the sheet of the end over the rim hyperplane is the whole
end wedge. -/
theorem endParam_image (he : ℓ e = 1) :
    (fun x : H × Half => endParam e x.1 x.2) '' {x | ℓ (x.1 - v₁) = 0} =
      recutEnd (fun w => ℓ (w - v₁)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact endParam_mem he hx x.2
  · intro z hz
    exact ⟨(rimBase ℓ e v₁ z,sheetCoord ℓ v₁ z hz.1),rimBase_mem he z,endParam_sheetCoord hz⟩

/-- Both parametrizations are injective over the rim hyperplane. -/
theorem tubeParam_injective (he : ℓ e = 1) {b b' : H} (hb : ℓ (b - v₁) = 0)
    (hb' : ℓ (b' - v₁) = 0) {p p' : Half} (eq : tubeParam e b p = tubeParam e b' p') :
    b = b' ∧ p = p' := by
  have base := congrArg (rimBase ℓ e v₁) eq
  rw [tubeParam,tubeParam,rimBase_wedgePoint he hb,rimBase_wedgePoint he hb'] at base
  subst base
  have root : plus p = plus p' := by
    have h₁ := halfCoord_wedgePoint (v₁:=v₁) he hb (plus p) (wedgePoint_mem_material b _)
    have h₂ := halfCoord_wedgePoint (v₁:=v₁) he hb (plus p') (wedgePoint_mem_material b _)
    rw [←h₁,←h₂]
    exact Prod.ext (congrArg (acrossCoord ℓ v₁) eq) (Subtype.ext (congrArg depthCoord eq))
  exact ⟨rfl,by rw [←foldPoint_plus p,root,foldPoint_plus]⟩

theorem endParam_injective (he : ℓ e = 1) {b b' : H} (hb : ℓ (b - v₁) = 0)
    (hb' : ℓ (b' - v₁) = 0) {p p' : Half} (eq : endParam e b p = endParam e b' p') :
    b = b' ∧ p = p' := by
  have base := congrArg (rimBase ℓ e v₁) eq
  rw [endParam,endParam,rimBase_wedgePoint he hb,rimBase_wedgePoint he hb'] at base
  subst base
  have root : minus p = minus p' := by
    have h₁ := halfCoord_wedgePoint (v₁:=v₁) he hb (minus p) (wedgePoint_mem_material b _)
    have h₂ := halfCoord_wedgePoint (v₁:=v₁) he hb (minus p') (wedgePoint_mem_material b _)
    rw [←h₁,←h₂]
    exact Prod.ext (congrArg (acrossCoord ℓ v₁) eq) (Subtype.ext (congrArg depthCoord eq))
  exact ⟨rfl,by rw [←foldPoint_minus p,root,foldPoint_minus]⟩

/-! ### The gluing along the cut -/

/-- On the closed negative boundary ray of the sheets the two
parametrizations agree, and the common value is on the cut. -/
theorem tubeParam_eq_endParam (he : ℓ e = 1) {b : H} (hb : ℓ (b - v₁) = 0) {s : ℝ}
    (hs : s ≤ 0) :
    tubeParam e b (s,⟨0,le_refl (0:ℝ)⟩) = endParam e b (s,⟨0,le_refl (0:ℝ)⟩) ∧
      tubeParam e b (s,⟨0,le_refl (0:ℝ)⟩) ∈ recutFace (fun w => ℓ (w - v₁)) := by
  have same : tubeParam e b (s,⟨0,le_refl (0:ℝ)⟩) = endParam e b (s,⟨0,le_refl (0:ℝ)⟩) :=
    congrArg (wedgePoint e b) (plus_eq_minus_of_nonpos s hs)
  refine ⟨same,?_⟩
  rw [←recutEnd_inter_recutTube]
  exact ⟨same ▸ endParam_mem he hb _,tubeParam_mem he hb _⟩

/-- A point of the tube sheet and a point of the end sheet have the same
image exactly when they are the same point of the closed negative boundary
ray over the same rim point. -/
theorem tubeParam_eq_endParam_iff (he : ℓ e = 1) {b b' : H} (hb : ℓ (b - v₁) = 0)
    (hb' : ℓ (b' - v₁) = 0) {p p' : Half} :
    tubeParam e b p = endParam e b' p' ↔ b = b' ∧ p = p' ∧ p.2.val = 0 ∧ p.1 ≤ 0 := by
  constructor
  · intro eq
    have base := congrArg (rimBase ℓ e v₁) eq
    rw [tubeParam,endParam,rimBase_wedgePoint he hb,rimBase_wedgePoint he hb'] at base
    subst base
    have across := congrArg (acrossCoord ℓ v₁) eq
    rw [tubeParam,endParam,acrossCoord_wedgePoint he hb,acrossCoord_wedgePoint he hb] at across
    have depth := congrArg depthCoord eq
    rw [tubeParam,endParam,depthCoord_wedgePoint,depthCoord_wedgePoint] at depth
    have zero : (plus p).1 = 0 :=
      le_antisymm (across ▸ minus_fst_nonpos p') (plus_fst_nonneg p)
    have zero' : (minus p').1 = 0 := across ▸ zero
    obtain ⟨flat,neg⟩ := ray_of_plus_fst_eq_zero zero
    have fold : foldPoint (plus p) = foldPoint (minus p') :=
      congrArg foldPoint (Prod.ext (zero.trans zero'.symm) (Subtype.ext depth))
    rw [foldPoint_plus,foldPoint_minus] at fold
    exact ⟨rfl,fold,flat,neg⟩
  · rintro ⟨rfl,rfl,flat,neg⟩
    have shape : p = (p.1,⟨0,le_refl (0:ℝ)⟩) := Prod.ext rfl (Subtype.ext flat)
    rw [shape]
    exact (tubeParam_eq_endParam he hb neg).1

/-! ### Smoothness off the glued ray -/

/-- The linear half plane coordinates with signed entries. -/
def wedgeOfPlane (e : H) (b : H) (r : ℝ × ℝ) : H × ℝ := (b - (r.1 + r.2) • e,-r.2)

/-- Off the closed glued ray the parametrization of the tube is the linear
map of the smooth square root `sheetTransition`. -/
theorem tubeParam_eq_sheetTransition (e b : H) (p : Half)
    (h : 0 < BridgeSlitRim.across p.1 p.2.val) :
    tubeParam e b p = wedgeOfPlane e b (BridgeSlitRim.sheetTransition (p.1,p.2.val)) := by
  rw [BridgeSlitRim.sheetTransition_agrees p h]
  rfl

/-- Off the closed glued ray the parametrization of the end is the linear
map of the reflected smooth square root. -/
theorem endParam_eq_sheetTransition (e b : H) (p : Half)
    (h : 0 < BridgeSlitRim.across p.1 p.2.val) :
    endParam e b p = wedgeOfPlane e b
      (-(BridgeSlitRim.sheetTransition (p.1,p.2.val)).1,
        (BridgeSlitRim.sheetTransition (p.1,p.2.val)).2) := by
  rw [BridgeSlitRim.sheetTransition_agrees p h]
  rfl

/-- These formulas are smooth in the rim point and in the signed sheet
coordinates, at every point off the closed glued ray, the free boundary
of the sheet included. -/
theorem contDiffAt_wedge_sheetTransition (e : H) (b : H) {r : ℝ × ℝ}
    (h : 0 < BridgeSlitRim.length r.1 r.2 + r.1) :
    ContDiffAt ℝ ∞ (fun x : H × (ℝ × ℝ) =>
        wedgeOfPlane e x.1 (BridgeSlitRim.sheetTransition x.2)) (b,r) ∧
      ContDiffAt ℝ ∞ (fun x : H × (ℝ × ℝ) => wedgeOfPlane e x.1
        (-(BridgeSlitRim.sheetTransition x.2).1,(BridgeSlitRim.sheetTransition x.2).2)) (b,r) := by
  have root : ContDiffAt ℝ ∞ (fun x : H × (ℝ × ℝ) => BridgeSlitRim.sheetTransition x.2) (b,r) :=
    ContDiffAt.comp (b,r) (BridgeSlitRim.smooth_sheetTransition h) contDiffAt_snd
  have r₁ : ContDiffAt ℝ ∞ (fun x : H × (ℝ × ℝ) => (BridgeSlitRim.sheetTransition x.2).1) (b,r) :=
    ContDiffAt.comp (b,r) contDiffAt_fst root
  have r₂ : ContDiffAt ℝ ∞ (fun x : H × (ℝ × ℝ) => (BridgeSlitRim.sheetTransition x.2).2) (b,r) :=
    ContDiffAt.comp (b,r) contDiffAt_snd root
  exact ⟨(contDiffAt_fst.sub ((r₁.add r₂).smul contDiffAt_const)).prodMk r₂.neg,
    (contDiffAt_fst.sub ((r₁.neg.add r₂).smul contDiffAt_const)).prodMk r₂.neg⟩

end ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration
