import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCapModel
import ExtendibilityPaper.SectionNine.ShorteningCapFamily
import ExtendibilityPaper.Geometry.SmoothConvexRadialDiffeomorph

/-! The material body of the quantitative cap. In the normal coordinates of
the unit hairpin it is the convex smooth sublevel
`‖transverse m‖² ≤ capProfile ρ ((m 0)² - 7/2)`. On both straight arms the
quantity `(m 0)² - 7/2` is an affine physical arclength, so the two ends are
rigid copies of the explicit straight capped cylinder; elsewhere the body is
the exact solid cylinder of radius `ρ`. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
open Geometry Set Metric Real
open scoped Manifold ContDiff RealInnerProductSpace Topology
variable {d : ℕ}

/-- Arm coordinates: the transverse part is kept, the axial coordinate is the
(shifted) physical distance travelled away from the bend. -/
def armCoord (d : ℕ) (m : Hairpin.Ambient d) : Hairpin.Ambient d :=
  Hairpin.plane d ((m 0)^2 - 7/2) 0 + Hairpin.transverse d m

def matFun (d : ℕ) (ρ : ℝ) (m : Hairpin.Ambient d) : ℝ :=
  ‖Hairpin.transverse d m‖^2 - capProfile ρ ((m 0)^2 - 7/2)

theorem transverse_zero (x : Hairpin.Ambient d) : Hairpin.transverse d x 0 = 0 := by
  simp [Hairpin.transverse]

theorem transverse_add (x y : Hairpin.Ambient d) :
    Hairpin.transverse d (x+y) = Hairpin.transverse d x + Hairpin.transverse d y := by
  simp only [Hairpin.transverse,Hairpin.plane,PiLp.add_apply,add_smul,zero_smul,add_zero]
  abel

theorem transverse_smul (a : ℝ) (x : Hairpin.Ambient d) :
    Hairpin.transverse d (a • x) = a • Hairpin.transverse d x := by
  simp [Hairpin.transverse,Hairpin.plane,smul_sub,smul_smul]

theorem transverse_plane_add (a : ℝ) (x : Hairpin.Ambient d) :
    Hairpin.transverse d (Hairpin.plane d a 0 + x) = Hairpin.transverse d x := by
  simp only [Hairpin.transverse,Hairpin.plane,PiLp.add_apply,add_smul,zero_smul,add_zero]
  simp

theorem transverse_transverse (x : Hairpin.Ambient d) :
    Hairpin.transverse d (Hairpin.transverse d x) = Hairpin.transverse d x := by
  simp [Hairpin.transverse,Hairpin.plane]

theorem armCoord_zero (m : Hairpin.Ambient d) : armCoord d m 0 = (m 0)^2 - 7/2 := by
  simp [armCoord,transverse_zero]

theorem transverse_armCoord (m : Hairpin.Ambient d) :
    Hairpin.transverse d (armCoord d m) = Hairpin.transverse d m := by
  rw [armCoord,transverse_plane_add,transverse_transverse]

theorem matFun_eq_model (ρ : ℝ) (m : Hairpin.Ambient d) :
    matFun d ρ m = model d ρ (armCoord d m) := by
  rw [matFun,model,transverse_armCoord,armCoord_zero]

theorem transverse_contDiff : ContDiff ℝ ∞ (Hairpin.transverse d) := by
  unfold Hairpin.transverse Hairpin.plane
  fun_prop

theorem armCoord_contDiff : ContDiff ℝ ∞ (armCoord d) := by
  unfold armCoord Hairpin.transverse Hairpin.plane
  fun_prop

theorem matFun_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (matFun d ρ) := by
  have h : matFun d ρ = model d ρ ∘ armCoord d := funext (matFun_eq_model ρ)
  rw [h]
  exact (model_contDiff d ρ).comp armCoord_contDiff

private theorem norm_sq_convex (u v : Hairpin.Ambient d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : ‖a • u + b • v‖^2 ≤ a*‖u‖^2 + b*‖v‖^2 := by
  have h := norm_add_sq_real (a • u) (b • v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    real_inner_smul_left,real_inner_smul_right] at h
  have hc := real_inner_le_norm u v
  have hsq : 2*(‖u‖*‖v‖) ≤ ‖u‖^2+‖v‖^2 := by nlinarith [sq_nonneg (‖u‖-‖v‖)]
  have hb' : b = 1-a := by linarith
  subst hb'
  have hprod : 0 ≤ a*(1-a) := mul_nonneg ha hb
  nlinarith [mul_le_mul_of_nonneg_left (hc.trans (by linarith : ‖u‖*‖v‖ ≤ (‖u‖^2+‖v‖^2)/2)) hprod]

theorem matFun_convex {ρ : ℝ} (hρ : 0 < ρ) : ConvexOn ℝ univ (matFun d ρ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have ht : Hairpin.transverse d (a • x + b • y) =
      a • Hairpin.transverse d x + b • Hairpin.transverse d y := by
    rw [transverse_add,transverse_smul,transverse_smul]
  have h₁ := norm_sq_convex (Hairpin.transverse d x) (Hairpin.transverse d y) ha hb hab
  have hax : ((a • x + b • y) 0)^2 ≤ a*(x 0)^2 + b*(y 0)^2 := by
    have hb' : b = 1-a := by linarith
    subst hb'
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0-y 0))]
  have hmono : lift ((((a • x + b • y) 0)^2-7/2)/ρ) ≤
      lift (a*(((x 0)^2-7/2)/ρ) + b*(((y 0)^2-7/2)/ρ)) := by
    apply lift_mono
    have he : a*(((x 0)^2-7/2)/ρ) + b*(((y 0)^2-7/2)/ρ) =
        (a*(x 0)^2+b*(y 0)^2-7/2)/ρ := by
      have hb' : b = 1-a := by linarith
      subst hb'
      field_simp
      ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  have hconv := lift_convex.2 (mem_univ (((x 0)^2-7/2)/ρ)) (mem_univ (((y 0)^2-7/2)/ρ)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hl := hmono.trans hconv
  simp only [matFun,capProfile,smul_eq_mul]
  rw [ht]
  have hρ2 : 0 < ρ^2 := by positivity
  have hb' : b = 1-a := by linarith
  subst hb'
  nlinarith [mul_le_mul_of_nonneg_left hl hρ2.le]

/-- The body lies in the solid cylinder of radius `ρ` over a bounded axial range. -/
theorem matFun_enclosed {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d} (hm : matFun d ρ m ≤ 0) :
    ‖Hairpin.transverse d m‖ ≤ ρ ∧ (m 0)^2 ≤ 7/2 + 8*ρ := by
  have hsq : ‖Hairpin.transverse d m‖^2 ≤ capProfile ρ ((m 0)^2-7/2) := by
    unfold matFun at hm; linarith
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mp (hsq.trans (capProfile_le _))
  · by_contra! h
    have := capProfile_neg hρ (show 8*ρ < (m 0)^2-7/2 by linarith)
    nlinarith [sq_nonneg ‖Hairpin.transverse d m‖]

theorem matFun_axial {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) {m : Hairpin.Ambient d}
    (hm : matFun d ρ m ≤ 0) : |m 0| ≤ 2 := by
  have h := (matFun_enclosed hρ hm).2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (m 0+2)],by nlinarith [sq_nonneg (m 0-2)]⟩

theorem matFun_compact {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    IsCompact {m : Hairpin.Ambient d | matFun d ρ m ≤ 0} := by
  apply Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (matFun_contDiff ρ).continuous continuous_const)
  apply (Metric.isBounded_closedBall (x := (0 : Hairpin.Ambient d)) (r := 3)).subset
  intro m hm
  have h₁ := matFun_enclosed hρ hm
  have hsplit := Hairpin.norm_axial_split d m
  rw [mem_closedBall,dist_zero_right]
  have ht : ‖Hairpin.transverse d m‖^2 ≤ ρ^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h₁.1 2
  nlinarith [norm_nonneg m,h₁.2]

theorem matFun_origin {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    matFun d ρ (0 : Hairpin.Ambient d) < 0 := by
  have h : capProfile ρ (((0 : Hairpin.Ambient d) 0)^2-7/2) = ρ^2 :=
    capProfile_cylinder hρ (by simp; linarith)
  unfold matFun
  rw [h]
  simp [Hairpin.transverse,Hairpin.plane]
  positivity

/-- Exact circular sections over the whole forward parameter range. -/
theorem matFun_section {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : (m 0)^2 ≤ 7/2-ρ) : matFun d ρ m = ‖Hairpin.transverse d m‖^2 - ρ^2 := by
  unfold matFun
  rw [capProfile_cylinder hρ (by linarith)]

/-- The ambient radial diffeomorphism from the unit ball onto the body. -/
def radial (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    Diffeomorph (𝓡 (d+2)) (𝓡 (d+2)) (Hairpin.Ambient d) (Hairpin.Ambient d) ∞ :=
  SmoothConvexRadial.diffeomorph (matFun_contDiff ρ) (matFun_convex hρ)
    (matFun_compact hρ hρ') (matFun_origin hρ hρ')

theorem radial_sublevel {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (x : Hairpin.Ambient d) :
    matFun d ρ (radial d hρ hρ' x) ≤ 0 ↔ ‖x‖ ≤ 1 :=
  SmoothConvexRadial.mem_sublevel_iff (matFun_contDiff ρ) (matFun_convex hρ)
    (matFun_compact hρ hρ') (matFun_origin hρ hρ') x

theorem radial_level {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (x : Hairpin.Ambient d) :
    matFun d ρ (radial d hρ hρ' x) = 0 ↔ ‖x‖ = 1 :=
  SmoothConvexRadial.mem_level_iff (matFun_contDiff ρ) (matFun_convex hρ)
    (matFun_compact hρ hρ') (matFun_origin hρ hρ') x

theorem radial_image {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    radial d hρ hρ' '' closedBall (0 : Hairpin.Ambient d) 1 = {m | matFun d ρ m ≤ 0} :=
  SmoothConvexRadial.image_closedBall (matFun_contDiff ρ) (matFun_convex hρ)
    (matFun_compact hρ hρ') (matFun_origin hρ hρ')

/-- Transverse dilation by an axially varying factor. -/
def stretch (d : ℕ) (k : ℝ → ℝ) (x : Hairpin.Ambient d) : Hairpin.Ambient d :=
  Hairpin.plane d (x 0) 0 + k (x 0) • Hairpin.transverse d x

theorem stretch_axis (k : ℝ → ℝ) (x : Hairpin.Ambient d) : stretch d k x 0 = x 0 := by
  simp [stretch,transverse_zero]

theorem stretch_transverse (k : ℝ → ℝ) (x : Hairpin.Ambient d) :
    Hairpin.transverse d (stretch d k x) = k (x 0) • Hairpin.transverse d x := by
  rw [stretch,transverse_plane_add,transverse_smul,transverse_transverse]

theorem plane_add_transverse (x : Hairpin.Ambient d) :
    Hairpin.plane d (x 0) 0 + Hairpin.transverse d x = x := by
  simp [Hairpin.transverse]

theorem stretch_one (x : Hairpin.Ambient d) : stretch d (fun _ => 1) x = x := by
  rw [stretch,one_smul,plane_add_transverse]

private theorem undo_stretch {k l : ℝ → ℝ} (h : ∀ t, l t * k t = 1) (x : Hairpin.Ambient d) :
    stretch d l (stretch d k x) = x := by
  rw [stretch,stretch_axis,stretch_transverse,smul_smul,h,one_smul,plane_add_transverse]

theorem stretch_contDiff {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (stretch d k) := by
  unfold stretch Hairpin.transverse Hairpin.plane
  fun_prop

def stretchDiffeo (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hpos : ∀ t, 0 < k t) :
    Diffeomorph (𝓡 (d+2)) (𝓡 (d+2)) (Hairpin.Ambient d) (Hairpin.Ambient d) ∞ where
  toFun := stretch d k
  invFun := stretch d (fun t => (k t)⁻¹)
  left_inv := undo_stretch (fun t => inv_mul_cancel₀ (hpos t).ne')
  right_inv := undo_stretch (fun t => mul_inv_cancel₀ (hpos t).ne')
  contMDiff_toFun := (stretch_contDiff hk).contMDiff
  contMDiff_invFun := (stretch_contDiff (hk.inv (fun t => (hpos t).ne'))).contMDiff

/-- Thinness of the tube relative to the fixed unit hairpin: the normal chart
is injective and regular on the doubled tube, and the core curvature is
small at the scale of the tube. -/
structure Thin (d : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/16
  inj : InjOn (Hairpin.bendChart d 0 1) {x | ‖Hairpin.transverse d x‖ ≤ 2*ρ}
  reg : ∀ x : Hairpin.Ambient d, x 0 ∈ Icc (-2:ℝ) 2 → ‖Hairpin.transverse d x‖ ≤ ρ →
    Function.Injective (fderiv ℝ (Hairpin.bendChart d 0 1) x)
  curv : ∀ v ∈ Icc (-2:ℝ) 2, ρ * ‖deriv (deriv (Hairpin.core d 0 1)) v‖ ≤
    ‖deriv (Hairpin.core d 0 1) v‖^2/2

private theorem injective_on_strip {δ : ℝ}
    (hδ : ∀ x y : ℝ, ∀ z : Hairpin.Ambient d,
      dist z (Hairpin.core d 0 1 x) ≤ δ → dist z (Hairpin.core d 0 1 y) ≤ δ →
      ⟪Hairpin.core d 0 1 x-z,deriv (Hairpin.core d 0 1) x⟫=0 →
      ⟪Hairpin.core d 0 1 y-z,deriv (Hairpin.core d 0 1) y⟫=0 → x=y) :
    InjOn (Hairpin.bendChart d 0 1) {x | ‖Hairpin.transverse d x‖ ≤ δ} := by
  intro x hx y hy he
  let n (z : Hairpin.Ambient d) := Hairpin.normalFrame (z 0) (Hairpin.transverse d z)
  have hn (z : Hairpin.Ambient d) :
      ⟪n z,deriv (Hairpin.core d 0 1) (z 0)⟫=0 := by
    dsimp only [n]
    rw [Hairpin.normalFrame_coordinates]
    simp [Hairpin.transverse]
  have hd (z : Hairpin.Ambient d) : dist (Hairpin.bendChart d 0 1 z) (Hairpin.core d 0 1 (z 0)) =
      ‖Hairpin.transverse d z‖ := by simp [Hairpin.bendChart,dist_eq_norm,Hairpin.normalFrame_norm]
  have hp (z : Hairpin.Ambient d) : ⟪Hairpin.core d 0 1 (z 0)-Hairpin.bendChart d 0 1 z,
      deriv (Hairpin.core d 0 1) (z 0)⟫=0 := by
    change ⟪_ - (_+n z),_⟫=0
    simp [hn]
  have hax := hδ (x 0) (y 0) (Hairpin.bendChart d 0 1 x)
    ((hd x).trans_le hx) (he ▸ (hd y).trans_le hy) (hp x) (he ▸ hp y)
  change Hairpin.core d 0 1 (x 0)+n x = Hairpin.core d 0 1 (y 0)+n y at he
  rw [hax] at he
  have hh := add_left_cancel he
  unfold n at hh
  rw [hax] at hh
  have htrans := Hairpin.normalFrame_injective _ hh
  simpa [Hairpin.transverse,hax] using htrans

/-- All sufficiently thin tubes about the unit hairpin are thin in the above sense. -/
theorem exists_thin (d : ℕ) : ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → Thin d ρ := by
  obtain ⟨δ,hδ,hunit⟩ := Hairpin.unit_normal_radius d
  obtain ⟨s,hs,hreg⟩ := Hairpin.bendChart_uniform_regular d (-2) 2
  have hsm : ContDiff ℝ ∞ (deriv (Hairpin.core d 0 1)) :=
    (contDiff_infty_iff_deriv.mp (Hairpin.core_smooth d 0 1)).2
  have hsm2 : ContDiff ℝ ∞ (deriv (deriv (Hairpin.core d 0 1))) :=
    (contDiff_infty_iff_deriv.mp hsm).2
  obtain ⟨v₀,_,hmin⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_isMinOn
    ⟨0,by norm_num⟩ hsm.continuous.norm.continuousOn
  have hc₁ : 0 < ‖deriv (Hairpin.core d 0 1) v₀‖ :=
    norm_pos_iff.mpr (Hairpin.core_regular d 0 (by norm_num) v₀)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hsm2.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  let c₁ := ‖deriv (Hairpin.core d 0 1) v₀‖^2
  have hc₁' : 0 < c₁ := by positivity
  refine ⟨min (1/16) (min (δ/2) (min s (c₁/(2*(C+1))))),by positivity,?_⟩
  intro ρ hρ hle
  have h₁ : ρ ≤ 1/16 := hle.trans (min_le_left _ _)
  have h₂ : ρ ≤ δ/2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ρ ≤ s := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ : ρ ≤ c₁/(2*(C+1)) :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hρ,h₁,?_,?_,?_⟩
  · exact (injective_on_strip (fun x y z => hunit x y z)).mono
      (fun x hx => le_trans (show ‖Hairpin.transverse d x‖ ≤ 2*ρ from hx) (by linarith))
  · exact fun x hx ht => hreg x hx (ht.trans h₃)
  · intro v hv
    have hlow : c₁ ≤ ‖deriv (Hairpin.core d 0 1) v‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (isMinOn_iff.mp hmin v hv) 2
    have hup : ‖deriv (deriv (Hairpin.core d 0 1)) v‖ ≤ C := hC v hv
    have h₅ : ρ*(2*(C+1)) ≤ c₁ := (le_div_iff₀ (by positivity)).mp h₄
    nlinarith [mul_le_mul_of_nonneg_left hup hρ.le,norm_nonneg (deriv (deriv (Hairpin.core d 0 1)) v)]

def composeDisk (F : SmoothDiskEmbedding (d+2)) (g : Hairpin.Ambient d → Hairpin.Ambient d)
    (hg : ContDiff ℝ ∞ g) (hi : InjOn g F.image)
    (hd : ∀ x ∈ F.image, Function.Injective (fderiv ℝ g x)) : SmoothDiskEmbedding (d+2) where
  map := ⟨g ∘ F.map,hg.contMDiff.comp F.map.contMDiff⟩
  injective := fun x y he => F.injective (hi (mem_range_self x) (mem_range_self y) he)
  differential_injective := by
    intro x
    change Function.Injective (mfderiv _ _ (g ∘ F.map) x)
    rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp)) (F.map.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (hd _ (mem_range_self x)).comp (F.differential_injective x)

section Disks
variable {ρ : ℝ} (h : Thin d ρ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hpos : ∀ t, 0 < k t)

/-- The stretched body in material coordinates, as a smooth closed disk. -/
def matDisk : SmoothDiskEmbedding (d+2) :=
  SmoothDiskEmbedding.ofAmbientDiffeomorph ((radial d h.pos h.small).trans (stretchDiffeo k hk hpos))

theorem matDisk_map (x : RoundBall.Source (d+2)) :
    (matDisk h k hk hpos).map x = stretch d k (radial d h.pos h.small x.val) :=
  SmoothDiskEmbedding.ofAmbientDiffeomorph_apply _ x

theorem matDisk_image :
    (matDisk h k hk hpos).image = stretch d k '' {m | matFun d ρ m ≤ 0} := by
  rw [matDisk,SmoothDiskEmbedding.ofAmbientDiffeomorph_image,←radial_image h.pos h.small,image_image]
  rfl

theorem matDisk_bounds (hle : ∀ t, k t ≤ 1) {y : Hairpin.Ambient d}
    (hy : y ∈ (matDisk h k hk hpos).image) :
    y 0 ∈ Icc (-2:ℝ) 2 ∧ ‖Hairpin.transverse d y‖ ≤ ρ := by
  rw [matDisk_image] at hy
  obtain ⟨m,hm,rfl⟩ := hy
  rw [stretch_axis,stretch_transverse,norm_smul,Real.norm_eq_abs,abs_of_pos (hpos _)]
  refine ⟨abs_le.mp (matFun_axial h.pos h.small hm),?_⟩
  calc
    _ ≤ 1*ρ := mul_le_mul (hle _) (matFun_enclosed h.pos hm).1 (norm_nonneg _) zero_le_one
    _ = ρ := one_mul ρ

variable (hle : ∀ t, k t ≤ 1)

/-- The physical (bend-normalized) cap: the normal chart of the unit hairpin
applied to the stretched material body. -/
def capDisk : SmoothDiskEmbedding (d+2) :=
  composeDisk (matDisk h k hk hpos) (Hairpin.bendChart d 0 1) (Hairpin.smooth_bendChart d 0 1)
    (h.inj.mono (fun y hy => le_trans (matDisk_bounds h k hk hpos hle hy).2 (by linarith [h.pos])))
    (fun y hy => h.reg y (matDisk_bounds h k hk hpos hle hy).1 (matDisk_bounds h k hk hpos hle hy).2)

theorem capDisk_map (x : RoundBall.Source (d+2)) :
    (capDisk h k hk hpos hle).map x =
      Hairpin.bendChart d 0 1 (stretch d k (radial d h.pos h.small x.val)) :=
  congrArg (Hairpin.bendChart d 0 1) (matDisk_map h k hk hpos x)

theorem capDisk_image :
    (capDisk h k hk hpos hle).image =
      Hairpin.bendChart d 0 1 '' (stretch d k '' {m | matFun d ρ m ≤ 0}) := by
  rw [←matDisk_image h k hk hpos]
  exact range_comp (Hairpin.bendChart d 0 1) (matDisk h k hk hpos).map

end Disks

/-- A jointly smooth family of profiles gives a jointly smooth family of caps. -/
theorem capDisk_family_smooth {ρ : ℝ} (h : Thin d ρ) (k : ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => k z.1 z.2))
    (hk : ∀ t, ContDiff ℝ ∞ (k t)) (hpos : ∀ t s, 0 < k t s) (hle : ∀ t s, k t s ≤ 1) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ × RoundBall.Source (d+2) =>
        (capDisk h (k z.1) (hk z.1) (hpos z.1) (hle z.1)).map z.2) := by
  let g (z : ℝ × Hairpin.Ambient d) :=
    Hairpin.bendChart d 0 1 (stretch d (k z.1) (radial d h.pos h.small z.2))
  have hr : ContDiff ℝ ∞ (radial d h.pos h.small : Hairpin.Ambient d → Hairpin.Ambient d) :=
    (radial d h.pos h.small).contMDiff.contDiff
  have hg : ContDiff ℝ ∞ g := by
    apply (Hairpin.smooth_bendChart d 0 1).comp
    have hrad : ContDiff ℝ ∞ (fun z : ℝ × Hairpin.Ambient d => radial d h.pos h.small z.2) :=
      hr.comp contDiff_snd
    have hax : ContDiff ℝ ∞ (fun z : ℝ × Hairpin.Ambient d => (radial d h.pos h.small z.2) 0) := by
      fun_prop
    have hfac := hs.comp (f:=fun z : ℝ × Hairpin.Ambient d => (z.1,(radial d h.pos h.small z.2) 0))
      (contDiff_fst.prodMk hax)
    have htr : ContDiff ℝ ∞ (fun z : ℝ × Hairpin.Ambient d =>
        Hairpin.transverse d (radial d h.pos h.small z.2)) := transverse_contDiff.comp hrad
    unfold stretch Hairpin.plane
    fun_prop
  have hcoord : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓘(ℝ,ℝ).prod (𝓡 (d+2))) ∞
      (fun z : ℝ × RoundBall.Source (d+2) => (z.1,z.2.val)) :=
    contMDiff_fst.prodMk ((RoundBall.contMDiff_coe _).comp contMDiff_snd)
  have hgm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d+2))) (𝓡 (d+2)) ∞ g := by
    rw [←modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  apply (hgm.comp hcoord).congr
  intro z
  exact capDisk_map h (k z.1) (hk z.1) (hpos z.1) (hle z.1) z.2

/-- The Lemma 9.9 arm profile divided by `w/2`, as a function of the inverse
width parameter and of the hairpin parameter. -/
def widthFactor (K p c t v : ℝ) : ℝ :=
  1 - inverseWidth t * c * (smoothTransition (8*((3+1/p)+K*(2-v^2))-10) +
    smoothTransition (2*p*(K*(2-v^2)+3/16)-1/2))

theorem inverseWidth_bounds (t : ℝ) : 0 ≤ inverseWidth t ∧ inverseWidth t ≤ 1/4 := by
  unfold inverseWidth
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem widthFactor_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (K p t v : ℝ) :
    1/2 ≤ widthFactor K p c t v ∧ widthFactor K p c t v ≤ 1 := by
  have hi := inverseWidth_bounds t
  have hA := smoothTransition.nonneg (8*((3+1/p)+K*(2-v^2))-10)
  have hA' := smoothTransition.le_one (8*((3+1/p)+K*(2-v^2))-10)
  have hB := smoothTransition.nonneg (2*p*(K*(2-v^2)+3/16)-1/2)
  have hB' := smoothTransition.le_one (2*p*(K*(2-v^2)+3/16)-1/2)
  have hcoef : 0 ≤ inverseWidth t*c := mul_nonneg hi.1 hc
  have hcoef' : inverseWidth t*c ≤ 1/4 := (mul_le_of_le_one_right hi.1 hc').trans hi.2
  unfold widthFactor
  constructor
  · nlinarith [mul_le_mul hcoef' (add_le_add hA' hB') (add_nonneg hA hB) (by norm_num : (0:ℝ) ≤ 1/4)]
  · nlinarith [mul_nonneg hcoef (add_nonneg hA hB)]

theorem widthFactor_zero (K p c v : ℝ) : widthFactor K p c 0 v = 1 := by
  simp [widthFactor,inverseWidth]

theorem widthFactor_smooth (K p c : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => widthFactor K p c z.1 z.2) := by
  unfold widthFactor inverseWidth
  fun_prop (disch := intro z; positivity)

/-- In physical units the stretched radius is exactly the swept arm radius. -/
theorem widthFactor_physical {w K : ℝ} (hw : 0 < w) (hK : 0 < K) (p c t v : ℝ)
    (he : inverseWidth t = 1/w) :
    (K*w)*((1/(2*K))*widthFactor K p c t v) = sweepRadius (K*w) w p c (3*w+w/p) v := by
  unfold widthFactor sweepRadius arm
  rw [he]
  have hχ : 8/w*(3*w+w/p+K*w*(2-v^2))-10 = 8*((3+1/p)+K*(2-v^2))-10 := by
    field_simp
  have hh : 2*p/w*(3*w+w/p+K*w*(2-v^2)-stripStart w (3*w+w/p))-1/2 =
      2*p*(K*(2-v^2)+3/16)-1/2 := by
    unfold stripStart
    field_simp
    ring
  rw [hχ,hh]
  field_simp
  ring

private theorem sweep_supported_parameters {r w L : ℝ} (hw : 16 ≤ w) (hr : w ≤ r)
    (v : ℝ) (n x : Hairpin.Ambient d) (hn : ⟪n,deriv (Hairpin.core d 0 1) v⟫=0)
    (he : x = Hairpin.core d L r v+n) (hx : stripStart w L-2 ≤ x 0) :
    |v/2| ≤ 7/8 := by
  by_cases hv : |v| ≤ 1
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · have hne : v ≠ 0 := by rintro rfl; norm_num at hv
    rw [Hairpin.straight_tangent d (lt_of_not_ge hv),real_inner_smul_right,EuclideanSpace.inner_single_right] at hn
    have hn0 : n 0 = 0 := by simpa [hne] using hn
    rw [he] at hx
    change stripStart w L-2 ≤ Hairpin.core d L r v 0+n 0 at hx
    simp only [Hairpin.core,Hairpin.plane_zero,hn0,add_zero,stripStart] at hx
    have hsq : v^2 ≤ 3 := by
      by_contra! h
      nlinarith [mul_pos (by linarith : 0<r) (sub_pos.mpr h)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v+7/4),sq_nonneg (v-7/4)]

/-- Ahead of the circuit cutoff, the dilated cap is exactly the hairpin tube
of Lemma 9.9 at the width attached to the family parameter. -/
theorem capDisk_forward {ρ K : ℝ} (h : Thin d ρ) (hK : ρ = 1/(2*K)) (hK1 : 1 ≤ K) {p c : ℝ}
    (hp : 8 ≤ p) (hc : 0 ≤ c) (t w : ℝ) (hw : 16 ≤ w)
    (he : inverseWidth t = 1/w) (hk : ContDiff ℝ ∞ (widthFactor K p c t))
    (hpos : ∀ s, 0 < widthFactor K p c t s) (hle : ∀ s, widthFactor K p c t s ≤ 1)
    (x : Hairpin.Ambient d) (hx : stripStart w (3*w+w/p)-2 ≤ x 0) :
    x ∈ (fun y => Hairpin.plane d (3*w+w/p) 0+(K*w) • y) ''
        (capDisk h (widthFactor K p c t) hk hpos hle).image ↔
      x ∈ tube d (K*w) w p c (3*w+w/p) := by
  have hw₀ : 0 < w := by linarith
  have hK₀ : 0 < K := by linarith
  have hr₀ : 0 < K*w := mul_pos hK₀ hw₀
  have hrw : w ≤ K*w := by nlinarith
  have hL : 3*w ≤ 3*w+w/p := by have : 0 ≤ w/p := div_nonneg hw₀.le (by linarith); linarith
  rw [←normalSweep_iff_tube hw₀ hrw hc hp hL x (by unfold stripStart at hx; linarith)]
  let k := widthFactor K p c t
  have hrad (v : ℝ) : (K*w)*(ρ*k v) = sweepRadius (K*w) w p c (3*w+w/p) v := by
    rw [hK]; exact widthFactor_physical hw₀ hK₀ p c t v he
  rw [capDisk_image]
  constructor
  · rintro ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,rfl⟩
    have hm' : matFun d ρ m ≤ 0 := hm
    let v := m 0
    let n := (K*w) • Hairpin.normalFrame v (k v • Hairpin.transverse d m)
    refine ⟨v,n,?_,?_,?_⟩
    · rw [←hrad]
      have hkv : |k v| = k v := abs_of_pos (hpos v)
      simp only [n,norm_smul,Real.norm_eq_abs,abs_of_pos hr₀,Hairpin.normalFrame_norm,hkv]
      exact mul_le_mul_of_nonneg_left (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (matFun_enclosed h.pos hm').1 (hpos v).le) hr₀.le
    · simp [n,real_inner_smul_left,Hairpin.normalFrame_coordinates,transverse_zero]
    · change Hairpin.plane d (3*w+w/p) 0 + (K*w) • Hairpin.bendChart d 0 1 (stretch d k m) = _
      rw [Hairpin.bendChart,stretch_axis,stretch_transverse,Hairpin.core_rescale d (3*w+w/p) (K*w),
        smul_add,add_assoc]
  · rintro ⟨v,n,hn,hper,hxe⟩
    have hv := sweep_supported_parameters hw hrw v n x hper hxe hx
    have hv2 : v^2 ≤ 49/16 := by
      obtain ⟨hl,hu⟩ := abs_le.mp hv
      nlinarith
    let n' := (K*w)⁻¹ • n
    have hmem : n' ∈ {u : Hairpin.Ambient d | ‖u‖ ≤ ρ*k v ∧
        ⟪u,deriv (Hairpin.core d 0 1) v⟫=0} := by
      constructor
      · simp only [n',norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr₀]
        rw [inv_mul_le_iff₀ hr₀,hrad]
        exact hn
      · simp [n',real_inner_smul_left,hper]
    rw [←Hairpin.normalFrame_disk d 0 zero_lt_one v (ρ*k v)] at hmem
    obtain ⟨z,⟨hz,hlen⟩,heq⟩ := hmem
    have hz' : Hairpin.transverse d z = z := by simp [Hairpin.transverse,hz,Hairpin.plane]
    let m := Hairpin.plane d v 0 + (k v)⁻¹ • z
    have hm0 : m 0 = v := by simp [m,hz]
    have hmt : Hairpin.transverse d m = (k v)⁻¹ • z := by
      simp only [m]
      rw [transverse_plane_add,transverse_smul,hz']
    have hmem' : matFun d ρ m ≤ 0 := by
      rw [matFun_section h.pos (by rw [hm0]; linarith [h.small]),hmt,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos (hpos v)]
      have hb : (k v)⁻¹*‖z‖ ≤ ρ := by
        rw [inv_mul_le_iff₀ (hpos v)]
        linarith [mul_comm ρ (k v)]
      have h0 : 0 ≤ (k v)⁻¹*‖z‖ := mul_nonneg (inv_nonneg.mpr (hpos v).le) (norm_nonneg _)
      nlinarith
    refine ⟨Hairpin.bendChart d 0 1 (stretch d k m),⟨stretch d k m,⟨m,hmem',rfl⟩,rfl⟩,?_⟩
    change Hairpin.plane d (3*w+w/p) 0 + (K*w) • Hairpin.bendChart d 0 1 (stretch d k m) = x
    rw [Hairpin.bendChart,stretch_axis,stretch_transverse,hm0,hmt,smul_smul,
      mul_inv_cancel₀ (hpos v).ne',one_smul,heq,hxe,Hairpin.core_rescale d (3*w+w/p) (K*w),
      smul_add,add_assoc]
    simp only [n',smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]

end ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
