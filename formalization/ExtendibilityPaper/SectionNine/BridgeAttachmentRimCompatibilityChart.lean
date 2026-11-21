import ExtendibilityPaper.SectionNine.BridgeAttachmentRimCompatibility
import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRim

/-! The rim chart of an attachment against the collar coordinates of its two
sheets and the seam coordinates of its face.

Collar coordinates of the middle disk over a face chart `F` are `(τ,x)` with
`τ ≤ 0`: the point is `innerCollar F (τ,x) = (1 + τ) • F x`. Collar
coordinates of the end over `H` are `(τ,x)` with `0 ≤ τ`: the point is
`outerCollar H (τ,x) = (1 - τ) • H x`. Seam coordinates over the face are
both at once, the sign of `τ` selecting the sheet. Rim coordinates are the
values `(θ,(u,v))` of `RimData.rimChart`, read in `E × (ℝ × ℝ)` by `rimVal`.

Four explicit maps relate them. None involves the face charts.

* `rimToSeam (θ,(u,v)) = (-2uv,(1 + u² - v²) • θ)` is polynomial. For every
  `y`, with no restriction, the inverse rim chart at `y` is the point of
  the middle disk with collar coordinates `rimToSeam y` if `0 ≤ u` and the
  point of the end with these collar coordinates otherwise. So the inverse
  rim chart, written in the ambient coordinates of either ball through a
  smooth face chart, is a smooth map on the whole chart, the rim included.
* `middleToRim (τ,x) = (x/‖x‖,sheetTransition (‖x‖ - 1,-τ))` is the rim
  chart on the middle sheet off the face, and `endToRim` is its mirror
  image on the end sheet. They are smooth where `x ≠ 0` and the slit
  coordinates are off the glued ray, also through the free boundary of the
  sheet.
* `seamToRim (τ,x) = (x/‖x‖,seamTransition (‖x‖ - 1,-τ))` is the rim chart
  on both sheets off their free boundaries. It is smooth where `x ≠ 0` and
  the slit coordinates are off the free rays, also across the face.

Each of the last three has `rimToSeam` as a left inverse on its domain and
as a right inverse on the corresponding open part of the rim coordinates
over the unit sphere. All four commute with the turn of the face parameter,
which acts on rim coordinates by the turn of the rim direction alone.

The ordinary charts themselves are not constructed. A sheet coordinate of a
ball enters as an arbitrary map `Λ` with `innerCollar F (Λ w) = w` at the
point considered. Calibrated rim coordinates are obtained from these by the
planar statements of `BridgeAttachmentRimCompatibility`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim
  (Half Glue Slit foldPoint plus minus squareCoordinates sheetTransition seamTransition
    smooth_squareCoordinates smooth_sheetTransition smooth_seamTransition)
open ExtendibilityPaper.SectionNine.BridgeRimCompatibility
open LocalRim
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "T" => RoundBall.Boundary m
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
local notation "R" => Ambient m × (ℝ × ℝ)

/-! ### The four coordinate changes -/

/-- Rim coordinates read in a normed space. -/
def rimVal (y : T × Half) : R := (y.1.val,halfVal y.2)

/-- Collar or seam coordinates of the point with given rim coordinates. -/
def rimToSeam (y : R) : P :=
  (-(squareCoordinates y.2).2,(1+(squareCoordinates y.2).1) • y.1)

/-- Rim coordinates in terms of seam coordinates, on both sheets. -/
def seamToRim (p : P) : R := (‖p.2‖⁻¹ • p.2,seamTransition (‖p.2‖-1,-p.1))

/-- Rim coordinates in terms of the collar coordinates of the middle disk. -/
def middleToRim (p : P) : R := (‖p.2‖⁻¹ • p.2,sheetTransition (‖p.2‖-1,-p.1))

/-- Rim coordinates in terms of the collar coordinates of the end. -/
def endToRim (p : P) : R := (‖p.2‖⁻¹ • p.2,mirror (sheetTransition (‖p.2‖-1,p.1)))

omit [NeZero m] in
theorem rimVal_injective : Injective (rimVal : T × Half → R) := by
  intro a b eq
  have e₁ : (rimVal a).1 = (rimVal b).1 := congrArg Prod.fst eq
  have e₂ : (rimVal a).2 = (rimVal b).2 := congrArg Prod.snd eq
  exact Prod.ext (Subtype.ext e₁) (halfVal_injective e₂)

/-! ### Smoothness -/

omit [NeZero m] in
theorem contDiff_rimToSeam : ContDiff ℝ ∞ (rimToSeam : R → P) := by
  have sq : ContDiff ℝ ∞ (fun y : R => squareCoordinates y.2) :=
    smooth_squareCoordinates.comp contDiff_snd
  exact (contDiff_snd.comp sq).neg.prodMk
    ((contDiff_const.add (contDiff_fst.comp sq)).smul contDiff_fst)

omit [NeZero m] in
theorem contDiffAt_seamToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,-p.1) ∈ seamDomain) :
    ContDiffAt ℝ ∞ (seamToRim : P → R) p := by
  have hn : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖) p := contDiffAt_snd.norm ℝ hx
  have dir : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖⁻¹ • p.2) p :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have coord : ContDiffAt ℝ ∞ (fun p : P => ((‖p.2‖-1,-p.1) : ℝ × ℝ)) p :=
    (hn.sub contDiffAt_const).prodMk contDiffAt_fst.neg
  have root : ContDiffAt ℝ ∞ (fun p : P => seamTransition (‖p.2‖-1,-p.1)) p :=
    ContDiffAt.comp (g := seamTransition) (f := fun p : P => ((‖p.2‖-1,-p.1) : ℝ × ℝ)) p
      (smooth_seamTransition off) coord
  exact dir.prodMk root

omit [NeZero m] in
theorem contDiffAt_middleToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,-p.1) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (middleToRim : P → R) p := by
  have hn : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖) p := contDiffAt_snd.norm ℝ hx
  have dir : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖⁻¹ • p.2) p :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have coord : ContDiffAt ℝ ∞ (fun p : P => ((‖p.2‖-1,-p.1) : ℝ × ℝ)) p :=
    (hn.sub contDiffAt_const).prodMk contDiffAt_fst.neg
  have root : ContDiffAt ℝ ∞ (fun p : P => sheetTransition (‖p.2‖-1,-p.1)) p :=
    ContDiffAt.comp (g := sheetTransition) (f := fun p : P => ((‖p.2‖-1,-p.1) : ℝ × ℝ)) p
      (smooth_sheetTransition off) coord
  exact dir.prodMk root

omit [NeZero m] in
theorem contDiffAt_endToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,p.1) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (endToRim : P → R) p := by
  have hn : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖) p := contDiffAt_snd.norm ℝ hx
  have dir : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖⁻¹ • p.2) p :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have coord : ContDiffAt ℝ ∞ (fun p : P => ((‖p.2‖-1,p.1) : ℝ × ℝ)) p :=
    (hn.sub contDiffAt_const).prodMk contDiffAt_fst
  have root : ContDiffAt ℝ ∞ (fun p : P => sheetTransition (‖p.2‖-1,p.1)) p :=
    ContDiffAt.comp (g := sheetTransition) (f := fun p : P => ((‖p.2‖-1,p.1) : ℝ × ℝ)) p
      (smooth_sheetTransition off) coord
  have mir : ContDiffAt ℝ ∞ (fun p : P => mirror (sheetTransition (‖p.2‖-1,p.1))) p :=
    contDiff_mirror.contDiffAt.comp p root
  exact dir.prodMk mir

/-! ### Inverses -/

omit [NeZero m] in
theorem smul_inv_norm_smul {x : E} (hx : x ≠ 0) (s : ℝ) (hs : 1+s = ‖x‖) :
    (1+s) • ‖x‖⁻¹ • x = x := by
  rw [hs,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

omit [NeZero m] in
theorem rimToSeam_seamToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,-p.1) ∈ seamDomain) :
    rimToSeam (seamToRim p) = p := by
  have sq := square_seamTransition off
  refine Prod.ext ?_ ?_
  · change -(squareCoordinates (seamTransition (‖p.2‖-1,-p.1))).2 = p.1
    rw [sq]
    exact neg_neg p.1
  · change (1+(squareCoordinates (seamTransition (‖p.2‖-1,-p.1))).1) • ‖p.2‖⁻¹ • p.2 = p.2
    rw [sq]
    exact smul_inv_norm_smul hx _ (by ring)

omit [NeZero m] in
theorem rimToSeam_middleToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,-p.1) ∈ slitDomain) :
    rimToSeam (middleToRim p) = p := by
  have sq := square_sheetTransition off
  refine Prod.ext ?_ ?_
  · change -(squareCoordinates (sheetTransition (‖p.2‖-1,-p.1))).2 = p.1
    rw [sq]
    exact neg_neg p.1
  · change (1+(squareCoordinates (sheetTransition (‖p.2‖-1,-p.1))).1) • ‖p.2‖⁻¹ • p.2 = p.2
    rw [sq]
    exact smul_inv_norm_smul hx _ (by ring)

omit [NeZero m] in
theorem rimToSeam_endToRim {p : P} (hx : p.2 ≠ 0) (off : (‖p.2‖-1,p.1) ∈ slitDomain) :
    rimToSeam (endToRim p) = p := by
  have sq : squareCoordinates (mirror (sheetTransition (‖p.2‖-1,p.1))) =
      reflect (‖p.2‖-1,p.1) := by
    rw [squareCoordinates_mirror,square_sheetTransition off]
  refine Prod.ext ?_ ?_
  · change -(squareCoordinates (mirror (sheetTransition (‖p.2‖-1,p.1)))).2 = p.1
    rw [sq]
    exact neg_neg p.1
  · change (1+(squareCoordinates (mirror (sheetTransition (‖p.2‖-1,p.1)))).1) •
      ‖p.2‖⁻¹ • p.2 = p.2
    rw [sq]
    exact smul_inv_norm_smul hx (‖p.2‖-1) (by ring)

omit [NeZero m] in
theorem norm_rimToSeam {y : R} (unit : ‖y.1‖ = 1) (lvl : 0 < 1+(squareCoordinates y.2).1) :
    ‖(rimToSeam y).2‖ = 1+(squareCoordinates y.2).1 := by
  change ‖(1+(squareCoordinates y.2).1) • y.1‖ = _
  rw [norm_smul,Real.norm_of_nonneg lvl.le,unit,mul_one]

omit [NeZero m] in
theorem dir_rimToSeam {y : R} (unit : ‖y.1‖ = 1) (lvl : 0 < 1+(squareCoordinates y.2).1) :
    ‖(rimToSeam y).2‖⁻¹ • (rimToSeam y).2 = y.1 := by
  rw [norm_rimToSeam unit lvl]
  change (1+(squareCoordinates y.2).1)⁻¹ • (1+(squareCoordinates y.2).1) • y.1 = y.1
  rw [smul_smul,inv_mul_cancel₀ lvl.ne',one_smul]

omit [NeZero m] in
theorem seamToRim_rimToSeam {y : R} (unit : ‖y.1‖ = 1) (pos : 0 < y.2.2)
    (lvl : 0 < 1+(squareCoordinates y.2).1) : seamToRim (rimToSeam y) = y := by
  refine Prod.ext (dir_rimToSeam unit lvl) ?_
  change seamTransition (‖(rimToSeam y).2‖-1,- -(squareCoordinates y.2).2) = y.2
  rw [norm_rimToSeam unit lvl,neg_neg,add_sub_cancel_left]
  exact seamTransition_square pos

omit [NeZero m] in
theorem middleToRim_rimToSeam {y : R} (unit : ‖y.1‖ = 1) (pos : 0 < y.2.1)
    (lvl : 0 < 1+(squareCoordinates y.2).1) : middleToRim (rimToSeam y) = y := by
  refine Prod.ext (dir_rimToSeam unit lvl) ?_
  change sheetTransition (‖(rimToSeam y).2‖-1,- -(squareCoordinates y.2).2) = y.2
  rw [norm_rimToSeam unit lvl,neg_neg,add_sub_cancel_left]
  exact sheetTransition_square pos

omit [NeZero m] in
theorem endToRim_rimToSeam {y : R} (unit : ‖y.1‖ = 1) (neg : y.2.1 < 0)
    (lvl : 0 < 1+(squareCoordinates y.2).1) : endToRim (rimToSeam y) = y := by
  refine Prod.ext (dir_rimToSeam unit lvl) ?_
  change mirror (sheetTransition (‖(rimToSeam y).2‖-1,-(squareCoordinates y.2).2)) = y.2
  rw [norm_rimToSeam unit lvl,add_sub_cancel_left]
  have e : (((squareCoordinates y.2).1,-(squareCoordinates y.2).2) : ℝ × ℝ) =
      squareCoordinates (mirror y.2) := (squareCoordinates_mirror y.2).symm
  rw [e,sheetTransition_square (show 0 < (mirror y.2).1 from neg_pos.mpr neg),mirror_mirror]

/-! ### The turn of the face parameter -/

omit [NeZero m] in
theorem rimToSeam_turn (O : E ≃ₗᵢ[ℝ] E) (y : R) :
    rimToSeam (O y.1,y.2) = seamTurn O (rimToSeam y) :=
  Prod.ext rfl (map_smul O _ _).symm

omit [NeZero m] in
theorem seamToRim_turn (O : E ≃ₗᵢ[ℝ] E) (p : P) :
    seamToRim (seamTurn O p) = (O (seamToRim p).1,(seamToRim p).2) := by
  refine Prod.ext ?_ ?_
  · change ‖O p.2‖⁻¹ • O p.2 = O (‖p.2‖⁻¹ • p.2)
    rw [O.norm_map,map_smul]
  · change seamTransition (‖O p.2‖-1,-p.1) = seamTransition (‖p.2‖-1,-p.1)
    rw [O.norm_map]

omit [NeZero m] in
theorem middleToRim_turn (O : E ≃ₗᵢ[ℝ] E) (p : P) :
    middleToRim (seamTurn O p) = (O (middleToRim p).1,(middleToRim p).2) := by
  refine Prod.ext ?_ ?_
  · change ‖O p.2‖⁻¹ • O p.2 = O (‖p.2‖⁻¹ • p.2)
    rw [O.norm_map,map_smul]
  · change sheetTransition (‖O p.2‖-1,-p.1) = sheetTransition (‖p.2‖-1,-p.1)
    rw [O.norm_map]

omit [NeZero m] in
theorem endToRim_turn (O : E ≃ₗᵢ[ℝ] E) (p : P) :
    endToRim (seamTurn O p) = (O (endToRim p).1,(endToRim p).2) := by
  refine Prod.ext ?_ ?_
  · change ‖O p.2‖⁻¹ • O p.2 = O (‖p.2‖⁻¹ • p.2)
    rw [O.norm_map,map_smul]
  · change mirror (sheetTransition (‖O p.2‖-1,p.1)) = mirror (sheetTransition (‖p.2‖-1,p.1))
    rw [O.norm_map]

omit [NeZero m] in
theorem rimVal_turn (O : E ≃ₗᵢ[ℝ] E) (y : T × Half) :
    rimVal (turn O y.1,y.2) = (O (rimVal y).1,(rimVal y).2) := rfl

/-! ### The inverse rim chart -/

/-- The inverse rim chart is the point of the middle disk, or of the end,
whose collar coordinates are `rimToSeam` of the rim coordinates. There is no
restriction on the point: the rim itself is included. -/
theorem rimChart_symm_collar {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) (y : T × Half) :
    (0 ≤ y.2.1 → D.rimChart.symm y =
      Attachment.middle f h (innerCollar D.F (rimToSeam (rimVal y)))) ∧
    (¬ 0 ≤ y.2.1 → D.rimChart.symm y =
      Attachment.tip f h i (outerCollar D.H (rimToSeam (rimVal y)))) := by
  constructor
  · intro s
    have fv := foldPoint_val_of_nonneg s
    have e : ((-(foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) : P) =
        rimToSeam (rimVal y) := by
      refine Prod.ext ?_ ?_
      · change -(halfVal (foldPoint y.2)).2 = -(squareCoordinates (halfVal y.2)).2
        rw [fv]
      · change (1+(halfVal (foldPoint y.2)).1) • y.1.val =
          (1+(squareCoordinates (halfVal y.2)).1) • y.1.val
        rw [fv]
    change D.invFun y = _
    rw [D.invFun_of_nonneg s,sheetVec_eq_innerCollar,e]
  · intro s
    have fv := foldPoint_val_of_nonpos (not_le.mp s).le
    have e : (((foldPoint y.2).2.val,(1+(foldPoint y.2).1) • y.1.val) : P) =
        rimToSeam (rimVal y) := by
      refine Prod.ext ?_ ?_
      · change (halfVal (foldPoint y.2)).2 = -(squareCoordinates (halfVal y.2)).2
        rw [fv]
        rfl
      · change (1+(halfVal (foldPoint y.2)).1) • y.1.val =
          (1+(squareCoordinates (halfVal y.2)).1) • y.1.val
        rw [fv]
        rfl
    change D.invFun y = _
    rw [D.invFun_of_neg s,sheetVec_eq_outerCollar,e]

omit [NeZero m] in
/-- A smooth face chart read in the ambient space. -/
theorem contDiffOn_face_val {F : E → S} {U : Set E}
    (smooth : ContMDiffOn (𝓡 m) (𝓡 m) ∞ F U) : ContDiffOn ℝ ∞ (fun x => (F x).val) U :=
  contMDiffOn_iff_contDiffOn.mp
    ((RoundBall.contMDiff_boundary_coe (m+1)).comp_contMDiffOn smooth)

omit [NeZero m] in
/-- The inverse rim chart on the middle sheet in the ambient coordinates of
the middle ball: a smooth map of the rim coordinates, at the rim as well. -/
theorem contDiffOn_innerCollar_rimToSeam {F : E → S} {U : Set E}
    (smooth : ContMDiffOn (𝓡 m) (𝓡 m) ∞ F U) :
    ContDiffOn ℝ ∞ (fun y : R => innerCollar F (rimToSeam y)) {y | (rimToSeam y).2 ∈ U} := by
  have lvl : ContDiff ℝ ∞ (fun y : R => 1+(rimToSeam y).1) :=
    contDiff_const.add (contDiff_fst.comp contDiff_rimToSeam)
  have lab : ContDiff ℝ ∞ (fun y : R => (rimToSeam y).2) := contDiff_snd.comp contDiff_rimToSeam
  have both : ContDiffOn ℝ ∞ (fun y : R => (1+(rimToSeam y).1) • (F (rimToSeam y).2).val)
      {y | (rimToSeam y).2 ∈ U} :=
    lvl.contDiffOn.smul ((contDiffOn_face_val smooth).comp lab.contDiffOn (fun _ hy => hy))
  exact both

omit [NeZero m] in
/-- The inverse rim chart on the end sheet in the ambient coordinates of the
end ball. -/
theorem contDiffOn_outerCollar_rimToSeam {H : E → S} {U : Set E}
    (smooth : ContMDiffOn (𝓡 m) (𝓡 m) ∞ H U) :
    ContDiffOn ℝ ∞ (fun y : R => outerCollar H (rimToSeam y)) {y | (rimToSeam y).2 ∈ U} := by
  have lvl : ContDiff ℝ ∞ (fun y : R => 1-(rimToSeam y).1) :=
    contDiff_const.sub (contDiff_fst.comp contDiff_rimToSeam)
  have lab : ContDiff ℝ ∞ (fun y : R => (rimToSeam y).2) := contDiff_snd.comp contDiff_rimToSeam
  have both : ContDiffOn ℝ ∞ (fun y : R => (1-(rimToSeam y).1) • (H (rimToSeam y).2).val)
      {y | (rimToSeam y).2 ∈ U} :=
    lvl.contDiffOn.smul ((contDiffOn_face_val smooth).comp lab.contDiffOn (fun _ hy => hy))
  exact both

/-! ### The rim chart on the two sheets -/

omit [NeZero m] in
theorem annulus_ne_zero {ε : ℝ} (hε : ε < 1) {x : E} (xa : x ∈ annulus m ε) : x ≠ 0 := by
  intro c
  have lower : 1 - ε < ‖x‖ := xa.1
  rw [c,norm_zero] at lower
  linarith

/-- The rim chart at the point of the middle disk with collar coordinates
`p`. The depth coordinates of the point are `(‖p.2‖ - 1,-p.1)`. -/
theorem rimChart_middle_collar {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {p : P} (xa : p.2 ∈ annulus m D.ε) (lo : -D.δ < p.1) (hi : p.1 ≤ 0) :
    Attachment.middle f h (innerCollar D.F p) ∈ D.rimChart.source ∧
      ∃ q : Half, halfVal q = (‖p.2‖-1,-p.1) ∧
        D.rimChart (Attachment.middle f h (innerCollar D.F p)) =
          (unitDir (basePoint m) p.2,plus q) := by
  have hx : p.2 ≠ 0 := annulus_ne_zero D.ε_lt xa
  have lower : 1 - D.ε < ‖p.2‖ := xa.1
  have upper : ‖p.2‖ < 1 + D.ε := xa.2
  let q : Half := (‖p.2‖-1,⟨-p.1,by change (0:ℝ) ≤ -p.1; linarith⟩)
  have hq : q ∈ window D.ε D.δ :=
    ⟨abs_lt.mpr ⟨by change -D.ε < ‖p.2‖-1; linarith,by change ‖p.2‖-1 < D.ε; linarith⟩,
      by change -p.1 < D.δ; linarith⟩
  have e : sheetVec D.F (unitDir (basePoint m) p.2) q = innerCollar D.F p := by
    rw [sheetVec_eq_innerCollar]
    refine congrArg (innerCollar D.F) (Prod.ext (neg_neg p.1) ?_)
    change (1+(‖p.2‖-1)) • (unitDir (basePoint m) p.2).val = p.2
    rw [add_sub_cancel]
    exact norm_smul_unitDir (basePoint m) hx
  obtain ⟨src,val⟩ := D.rimChart_middle (unitDir (basePoint m) p.2) hq
  rw [e] at src val
  exact ⟨src,q,rfl,val⟩

/-- The rim chart at the point of the end with collar coordinates `p`. The
depth coordinates of the point are `(‖p.2‖ - 1,p.1)`. -/
theorem rimChart_tip_collar {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {p : P} (xa : p.2 ∈ annulus m D.ε) (lo : 0 ≤ p.1) (hi : p.1 < D.δ) :
    Attachment.tip f h i (outerCollar D.H p) ∈ D.rimChart.source ∧
      ∃ q : Half, halfVal q = (‖p.2‖-1,p.1) ∧
        D.rimChart (Attachment.tip f h i (outerCollar D.H p)) =
          (unitDir (basePoint m) p.2,minus q) := by
  have hx : p.2 ≠ 0 := annulus_ne_zero D.ε_lt xa
  have lower : 1 - D.ε < ‖p.2‖ := xa.1
  have upper : ‖p.2‖ < 1 + D.ε := xa.2
  let q : Half := (‖p.2‖-1,⟨p.1,lo⟩)
  have hq : q ∈ window D.ε D.δ :=
    ⟨abs_lt.mpr ⟨by change -D.ε < ‖p.2‖-1; linarith,by change ‖p.2‖-1 < D.ε; linarith⟩,hi⟩
  have e : sheetVec D.H (unitDir (basePoint m) p.2) q = outerCollar D.H p := by
    rw [sheetVec_eq_outerCollar]
    refine congrArg (outerCollar D.H) (Prod.ext rfl ?_)
    change (1+(‖p.2‖-1)) • (unitDir (basePoint m) p.2).val = p.2
    rw [add_sub_cancel]
    exact norm_smul_unitDir (basePoint m) hx
  obtain ⟨src,val⟩ := D.rimChart_tip (unitDir (basePoint m) p.2) hq
  rw [e] at src val
  exact ⟨src,q,rfl,val⟩

/-- Off the face, the rim chart on the middle sheet is `middleToRim` of the
collar coordinates. -/
theorem rimVal_rimChart_middle {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {p : P} (xa : p.2 ∈ annulus m D.ε) (lo : -D.δ < p.1) (hi : p.1 ≤ 0)
    (off : (‖p.2‖-1,-p.1) ∈ slitDomain) :
    rimVal (D.rimChart (Attachment.middle f h (innerCollar D.F p))) = middleToRim p := by
  obtain ⟨-,q,hq,val⟩ := rimChart_middle_collar D xa lo hi
  have dom : halfVal q ∈ slitDomain := by
    rw [hq]
    exact off
  rw [val]
  refine Prod.ext (unitDir_coe (basePoint m) (annulus_ne_zero D.ε_lt xa)) ?_
  change halfVal (plus q) = sheetTransition (‖p.2‖-1,-p.1)
  rw [plus_val dom,hq]

/-- Off the face, the rim chart on the end sheet is `endToRim` of the collar
coordinates. -/
theorem rimVal_rimChart_tip {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {p : P} (xa : p.2 ∈ annulus m D.ε) (lo : 0 ≤ p.1) (hi : p.1 < D.δ)
    (off : (‖p.2‖-1,p.1) ∈ slitDomain) :
    rimVal (D.rimChart (Attachment.tip f h i (outerCollar D.H p))) = endToRim p := by
  obtain ⟨-,q,hq,val⟩ := rimChart_tip_collar D xa lo hi
  have dom : halfVal q ∈ slitDomain := by
    rw [hq]
    exact off
  rw [val]
  refine Prod.ext (unitDir_coe (basePoint m) (annulus_ne_zero D.ε_lt xa)) ?_
  change halfVal (minus q) = mirror (sheetTransition (‖p.2‖-1,p.1))
  rw [minus_val dom,hq]

/-- Off the free boundaries, the rim chart is `seamToRim` of the seam
coordinates on both sheets: one formula across the face. -/
theorem rimVal_rimChart_seam {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {p : P} (xa : p.2 ∈ annulus m D.ε) (lo : -D.δ < p.1) (hi : p.1 < D.δ)
    (off : (‖p.2‖-1,-p.1) ∈ seamDomain) :
    (p.1 ≤ 0 →
      rimVal (D.rimChart (Attachment.middle f h (innerCollar D.F p))) = seamToRim p) ∧
    (0 ≤ p.1 →
      rimVal (D.rimChart (Attachment.tip f h i (outerCollar D.H p))) = seamToRim p) := by
  have hx := annulus_ne_zero D.ε_lt xa
  constructor
  · intro neg
    obtain ⟨-,q,hq,val⟩ := rimChart_middle_collar D xa lo neg
    have dom : halfVal q ∈ seamDomain := by
      rw [hq]
      exact off
    rw [val]
    refine Prod.ext (unitDir_coe (basePoint m) hx) ?_
    change halfVal (plus q) = seamTransition (‖p.2‖-1,-p.1)
    rw [plus_val_seam dom,hq]
  · intro pos
    obtain ⟨-,q,hq,val⟩ := rimChart_tip_collar D xa pos hi
    have dom : halfVal q ∈ seamDomain := by
      rw [hq]
      exact reflect_mem_seamDomain.mp off
    rw [val]
    refine Prod.ext (unitDir_coe (basePoint m) hx) ?_
    change halfVal (minus q) = seamTransition (‖p.2‖-1,-p.1)
    rw [minus_val_seam dom,hq]
    rfl

/-! ### The overlaps in rim coordinates -/

omit [NeZero m] in
/-- The slit coordinates of the point with rim coordinates `y` are the
square of the square-root coordinate. -/
theorem slit_coordinates_rimToSeam {y : R} (unit : ‖y.1‖ = 1)
    (lvl : 0 < 1+(squareCoordinates y.2).1) :
    ((‖(rimToSeam y).2‖-1,-(rimToSeam y).1) : ℝ × ℝ) = squareCoordinates y.2 := by
  rw [norm_rimToSeam unit lvl,add_sub_cancel_left]
  exact Prod.ext rfl (neg_neg _)

/-- A point of the target of the rim chart has collar coordinates in the
annulus of labels and within the depth of the chart, on the side of its
sheet. -/
theorem rimToSeam_mem {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {y : T × Half} (hy : y ∈ D.rimChart.target) :
    ‖(rimVal y).1‖ = 1 ∧ 0 < 1+(squareCoordinates (rimVal y).2).1 ∧
      (rimToSeam (rimVal y)).2 ∈ annulus m D.ε ∧
      -D.δ < (rimToSeam (rimVal y)).1 ∧ (rimToSeam (rimVal y)).1 < D.δ ∧
      (0 ≤ y.2.1 → (rimToSeam (rimVal y)).1 ≤ 0) ∧
      (y.2.1 ≤ 0 → 0 ≤ (rimToSeam (rimVal y)).1) := by
  have win : foldPoint y.2 ∈ window D.ε D.δ := hy
  have off := abs_lt.mp win.1
  have lvl : 2*|y.2.1| * y.2.2.val < D.δ := win.2
  have v0 : (0:ℝ) ≤ y.2.2.val := y.2.2.property
  have lower : -D.ε < y.2.1^2 - y.2.2.val^2 := off.1
  have ann : (1+(foldPoint y.2).1) • y.1.val ∈ annulus m D.ε :=
    (polar_mem_annulus D.ε_lt y.1 win).2
  have level : (rimToSeam (rimVal y)).1 = -(2*y.2.1*y.2.2.val) := rfl
  refine ⟨mem_sphere_zero_iff_norm.mp y.1.property,?_,ann,?_,?_,?_,?_⟩
  · change 0 < 1+(y.2.1^2 - y.2.2.val^2)
    linarith [D.ε_lt]
  · rw [level]
    rcases le_total 0 y.2.1 with pos | neg
    · rw [abs_of_nonneg pos] at lvl
      linarith
    · rw [abs_of_nonpos neg] at lvl
      nlinarith [mul_nonneg (neg_nonneg.mpr neg) v0,D.δ_pos]
  · rw [level]
    rcases le_total 0 y.2.1 with pos | neg
    · rw [abs_of_nonneg pos] at lvl
      nlinarith [mul_nonneg pos v0,D.δ_pos]
    · rw [abs_of_nonpos neg] at lvl
      linarith
  · intro pos
    rw [level]
    nlinarith [mul_nonneg pos v0]
  · intro neg
    rw [level]
    nlinarith [mul_nonneg (neg_nonneg.mpr neg) v0]

/-- The three overlaps of the rim chart with the ordinary coordinates, in
rim coordinates. On the open middle side, on the open end side and off the
boundary of the half plane, the corresponding coordinate change is smooth at
the collar coordinates of the point and returns its rim coordinates. Every
point of the target other than the rim lies in one of the three. -/
theorem rim_overlaps {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {y : T × Half} (hy : y ∈ D.rimChart.target) :
    (0 < y.2.1 → ContDiffAt ℝ ∞ (middleToRim : P → R) (rimToSeam (rimVal y)) ∧
      middleToRim (rimToSeam (rimVal y)) = rimVal y) ∧
    (y.2.1 < 0 → ContDiffAt ℝ ∞ (endToRim : P → R) (rimToSeam (rimVal y)) ∧
      endToRim (rimToSeam (rimVal y)) = rimVal y) ∧
    (0 < y.2.2.val → ContDiffAt ℝ ∞ (seamToRim : P → R) (rimToSeam (rimVal y)) ∧
      seamToRim (rimToSeam (rimVal y)) = rimVal y) ∧
    (halfVal y.2 ≠ (0,0) → 0 < y.2.1 ∨ y.2.1 < 0 ∨ 0 < y.2.2.val) := by
  obtain ⟨unit,lvl,ann,-,-,-,-⟩ := rimToSeam_mem D hy
  have hx : (rimToSeam (rimVal y)).2 ≠ 0 := annulus_ne_zero D.ε_lt ann
  have slit := slit_coordinates_rimToSeam unit lvl
  refine ⟨fun pos => ⟨?_,middleToRim_rimToSeam unit pos lvl⟩,
    fun neg => ⟨?_,endToRim_rimToSeam unit neg lvl⟩,
    fun pos => ⟨?_,seamToRim_rimToSeam unit pos lvl⟩,fun ne => ?_⟩
  · refine contDiffAt_middleToRim hx ?_
    rw [slit]
    exact square_mem_slitDomain pos
  · refine contDiffAt_endToRim hx ?_
    have e : ((‖(rimToSeam (rimVal y)).2‖-1,(rimToSeam (rimVal y)).1) : ℝ × ℝ) =
        squareCoordinates (mirror (rimVal y).2) := by
      rw [squareCoordinates_mirror,←slit]
      exact Prod.ext rfl (neg_neg _).symm
    rw [e]
    exact square_mem_slitDomain (show 0 < (mirror (rimVal y).2).1 from neg_pos.mpr neg)
  · refine contDiffAt_seamToRim hx ?_
    rw [slit]
    exact square_mem_seamDomain pos
  · by_contra no
    have u0 : y.2.1 = 0 :=
      le_antisymm (not_lt.mp fun c => no (Or.inl c)) (not_lt.mp fun c => no (Or.inr (Or.inl c)))
    have v0 : y.2.2.val = 0 :=
      le_antisymm (not_lt.mp fun c => no (Or.inr (Or.inr c))) y.2.2.property
    exact ne (Prod.ext u0 v0)

/-! ### Sheet coordinates of a ball -/

/-- The rim chart on the middle disk through any sheet coordinate `Λ` of the
ball: a map with `innerCollar D.F (Λ w) = w` at the point `w`. -/
theorem rimVal_rimChart_middle_of_collar {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {Λ : V → P} {w : V} (inv : innerCollar D.F (Λ w) = w)
    (xa : (Λ w).2 ∈ annulus m D.ε) (lo : -D.δ < (Λ w).1) (hi : (Λ w).1 ≤ 0)
    (off : (‖(Λ w).2‖-1,-(Λ w).1) ∈ slitDomain) :
    rimVal (D.rimChart (Attachment.middle f h w)) = middleToRim (Λ w) := by
  have eq := rimVal_rimChart_middle D xa lo hi off
  rwa [inv] at eq

/-- The rim chart on the end through any sheet coordinate `Λ` of the ball: a
map with `outerCollar D.H (Λ w) = w` at the point `w`. -/
theorem rimVal_rimChart_tip_of_collar {f h : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) {Λ : V → P} {w : V} (inv : outerCollar D.H (Λ w) = w)
    (xa : (Λ w).2 ∈ annulus m D.ε) (lo : 0 ≤ (Λ w).1) (hi : (Λ w).1 < D.δ)
    (off : (‖(Λ w).2‖-1,(Λ w).1) ∈ slitDomain) :
    rimVal (D.rimChart (Attachment.tip f h i w)) = endToRim (Λ w) := by
  have eq := rimVal_rimChart_tip D xa lo hi off
  rwa [inv] at eq

omit [NeZero m] in
/-- A smooth sheet coordinate of the middle ball gives a smooth rim
coordinate off the face. -/
theorem contDiffAt_middleToRim_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : X → P} {w : X} (smooth : ContDiffAt ℝ ∞ Λ w) (hx : (Λ w).2 ≠ 0)
    (off : (‖(Λ w).2‖-1,-(Λ w).1) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (fun v => middleToRim (Λ v)) w :=
  ContDiffAt.comp (g := middleToRim) w (contDiffAt_middleToRim hx off) smooth

omit [NeZero m] in
/-- A smooth sheet coordinate of the end ball gives a smooth rim coordinate
off the face. -/
theorem contDiffAt_endToRim_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : X → P} {w : X} (smooth : ContDiffAt ℝ ∞ Λ w) (hx : (Λ w).2 ≠ 0)
    (off : (‖(Λ w).2‖-1,(Λ w).1) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (fun v => endToRim (Λ v)) w :=
  ContDiffAt.comp (g := endToRim) w (contDiffAt_endToRim hx off) smooth

omit [NeZero m] in
/-- A smooth seam coordinate gives a smooth rim coordinate off the free
boundaries. -/
theorem contDiffAt_seamToRim_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : X → P} {w : X} (smooth : ContDiffAt ℝ ∞ Λ w) (hx : (Λ w).2 ≠ 0)
    (off : (‖(Λ w).2‖-1,-(Λ w).1) ∈ seamDomain) :
    ContDiffAt ℝ ∞ (fun v => seamToRim (Λ v)) w :=
  ContDiffAt.comp (g := seamToRim) w (contDiffAt_seamToRim hx off) smooth

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiff_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffAt_seamToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffAt_middleToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffAt_endToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimToSeam_seamToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimToSeam_middleToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimToSeam_endToRim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seamToRim_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.middleToRim_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.endToRim_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimToSeam_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.seamToRim_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.middleToRim_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.endToRim_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimChart_symm_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffOn_innerCollar_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contDiffOn_outerCollar_rimToSeam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimChart_middle_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimChart_tip_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_seam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimToSeam_mem,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rim_overlaps,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_middle_of_collar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_tip_of_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.rimVal_rimChart_seam
