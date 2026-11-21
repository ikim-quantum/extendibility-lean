import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCapMaterial
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness

/-! Explicit tameness of the limiting cap. On each straight arm the normal
chart of the hairpin is a rigid motion in arm coordinates, so the two ends
inherit the explicit reach of the straight capped cylinder; along the bend
the cap is an exact tube of radius `ρ` about the core. The global normal
strip of radius `ρ/48` is the chart image of the material normal strip. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
open Geometry Set Metric Real
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Hairpin (speed axisCos axisSin)
variable {d : ℕ}

theorem plane_add (a b c e : ℝ) :
    Hairpin.plane d a b + Hairpin.plane d c e = Hairpin.plane d (a+c) (b+e) := by
  unfold Hairpin.plane
  module

theorem height_deriv_arm {v : ℝ} (hv : 1 < |v|) : deriv Hairpin.height v = 0 := by
  have h := Hairpin.straight_tangent 0 hv
  rw [Hairpin.core_velocity] at h
  have h1 := congrArg (fun z : Hairpin.Ambient 0 => z 1) h
  simpa [Hairpin.plane] using h1

/-- On either straight arm the normal frame is a constant half-turn or the identity. -/
theorem normalFrame_arm {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) (x : Hairpin.Ambient d) :
    Hairpin.normalFrame v x = Hairpin.rotatePlane (-σ) 0 x := by
  have habs : 1 < |v| := by
    rcases hσ with rfl | rfl
    · exact lt_abs.mpr (Or.inl (by linarith))
    · exact lt_abs.mpr (Or.inr (by linarith))
  have hd := height_deriv_arm habs
  have hs : speed v = 2*|v| := by
    unfold speed
    rw [hd,show (-2*v)^2+(0:ℝ)^2 = (2*|v|)^2 by nlinarith [sq_abs v]]
    exact Real.sqrt_sq (by positivity)
  have hc : axisCos v = -σ := by
    unfold axisCos
    rw [hs]
    rcases hσ with rfl | rfl
    · have hv' : 0 < v := by linarith
      rw [abs_of_pos hv',div_eq_iff (by linarith : (2*v) ≠ 0)]
      ring
    · have hv' : v < 0 := by linarith
      rw [abs_of_neg hv',div_eq_iff (by linarith : (2*(-v)) ≠ 0)]
      ring
  have hsn : axisSin v = 0 := by
    unfold axisSin
    rw [hd,zero_div]
  unfold Hairpin.normalFrame
  rw [hc,hsn]

/-- The linear part of the normal chart in arm coordinates. -/
def armIsoL (d : ℕ) (σ : ℝ) : Hairpin.Ambient d →L[ℝ] Hairpin.Ambient d :=
  ContinuousLinearMap.id ℝ _ +
    (-2:ℝ) • (EuclideanSpace.proj (0 : Fin (d+2))).smulRight (EuclideanSpace.single 0 (1:ℝ)) +
    (-(σ+1)) • (EuclideanSpace.proj (1 : Fin (d+2))).smulRight (EuclideanSpace.single 1 (1:ℝ))

theorem armIsoL_apply (σ : ℝ) (z : Hairpin.Ambient d) :
    armIsoL d σ z = z + Hairpin.plane d (-2*z 0) (-(σ+1)*z 1) := by
  have h0 : (EuclideanSpace.proj (0 : Fin (d+2))) z = z 0 := rfl
  have h1 : (EuclideanSpace.proj (1 : Fin (d+2))) z = z 1 := rfl
  simp only [armIsoL,Hairpin.plane,add_apply,ContinuousLinearMap.id_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,h0,h1,smul_smul]
  module

theorem armIsoL_transverse (σ : ℝ) (x : Hairpin.Ambient d) :
    armIsoL d σ (Hairpin.transverse d x) = Hairpin.rotatePlane (-σ) 0 (Hairpin.transverse d x) := by
  rw [armIsoL_apply,Hairpin.rotatePlane,transverse_zero]
  congr 2 <;> ring

theorem armIsoL_axis (σ : ℝ) :
    armIsoL d σ (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)) =
      -EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) := by
  rw [armIsoL_apply]
  simp [Hairpin.plane]
  module

theorem armIsoL_norm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : Hairpin.Ambient d) :
    ‖armIsoL d σ z‖ = ‖z‖ := by
  rcases hσ with rfl | rfl
  · have h : armIsoL d 1 z = Hairpin.rotatePlane (-1) 0 z := by
      rw [armIsoL_apply,Hairpin.rotatePlane]
      congr 2 <;> ring
    rw [h]
    exact Hairpin.rotate_norm (by norm_num) z
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Hairpin.norm_axial_split d (armIsoL d (-1) z),Hairpin.norm_axial_split d z,armIsoL_apply]
    have ht : Hairpin.transverse d (z + Hairpin.plane d (-2*z 0) (-(-1+1)*z 1)) =
        Hairpin.transverse d z := by
      rw [add_comm,show (-(-1+1:ℝ)*z 1) = 0 by ring,transverse_plane_add]
    rw [ht]
    simp
    ring

/-- The same map as a linear isometry. -/
def armIso (d : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Hairpin.Ambient d →ₗᵢ[ℝ] Hairpin.Ambient d :=
  ⟨(armIsoL d σ).toLinearMap,armIsoL_norm hσ⟩

theorem armIsoL_inner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : Hairpin.Ambient d) :
    ⟪armIsoL d σ x,armIsoL d σ y⟫ = ⟪x,y⟫ :=
  (armIso d hσ).inner_map_map x y

theorem armIsoL_injective {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Function.Injective (armIsoL d σ) :=
  (armIso d hσ).injective

theorem height_arm {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) : Hairpin.height v = σ := by
  rcases hσ with rfl | rfl
  · exact Hairpin.height_upper (by linarith)
  · exact Hairpin.height_lower (by linarith)

/-- On each straight arm the normal chart is a rigid motion of arm coordinates. -/
theorem bendChart_arm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {m : Hairpin.Ambient d} (hm : 1 < σ*m 0) :
    Hairpin.bendChart d 0 1 m = Hairpin.plane d (-3/2) σ + armIsoL d σ (armCoord d m) := by
  have ht : armCoord d m = Hairpin.plane d ((m 0)^2-7/2) 0 + Hairpin.transverse d m := rfl
  rw [Hairpin.bendChart,Hairpin.core,height_arm hσ hm,normalFrame_arm hσ hm,←armIsoL_transverse,
    ht,map_add]
  have hp : armIsoL d σ (Hairpin.plane d ((m 0)^2-7/2) 0) = Hairpin.plane d (-((m 0)^2-7/2)) 0 := by
    rw [armIsoL_apply,Hairpin.plane_zero,Hairpin.plane_one,plane_add]
    congr 1 <;> ring
  rw [hp,←add_assoc,plane_add]
  congr 2 <;> ring

/-- The normal frame applied to the transverse part. -/
def frameField (d : ℕ) (m : Hairpin.Ambient d) : Hairpin.Ambient d :=
  Hairpin.normalFrame (m 0) (Hairpin.transverse d m)

theorem frameField_contDiff : ContDiff ℝ ∞ (frameField d) :=
  Hairpin.smooth_normalFrame.comp (f := fun x : Hairpin.Ambient d => (x 0,Hairpin.transverse d x))
    (by unfold Hairpin.transverse Hairpin.plane; fun_prop)

theorem frameField_norm (m : Hairpin.Ambient d) : ‖frameField d m‖ = ‖Hairpin.transverse d m‖ :=
  Hairpin.normalFrame_norm _ _

theorem frameField_perp (m : Hairpin.Ambient d) :
    ⟪frameField d m,deriv (Hairpin.core d 0 1) (m 0)⟫ = 0 := by
  rw [frameField,Hairpin.normalFrame_coordinates,transverse_zero,mul_zero]

/-- Un-normalized outward normal of the cap in material coordinates. -/
def capGrad (d : ℕ) (ρ : ℝ) (m : Hairpin.Ambient d) : Hairpin.Ambient d :=
  (2:ℝ) • frameField d m -
    (ρ * ramp (((m 0)^2-7/2)/ρ) / 6) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)

theorem capGrad_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (capGrad d ρ) := by
  have hr : ContDiff ℝ ∞ (fun m : Hairpin.Ambient d => ρ * ramp (((m 0)^2-7/2)/ρ) / 6) :=
    (contDiff_const.mul (ramp_contDiff.comp (f := fun m : Hairpin.Ambient d => ((m 0)^2-7/2)/ρ)
      (by fun_prop))).div_const 6
  exact (frameField_contDiff.const_smul (2:ℝ)).sub (hr.smul contDiff_const)

theorem capGrad_arm {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) :
    capGrad d ρ m = armIsoL d σ (SmoothLevel.scalarGradient (model d ρ) (armCoord d m)) := by
  rw [model_gradient d hρ,map_add,map_smul,map_smul,armIsoL_axis,armCoord_zero,transverse_armCoord,
    armIsoL_transverse,←normalFrame_arm hσ hm,capGrad,frameField,smul_neg,sub_eq_add_neg]

theorem capGrad_tube {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d} (hm : (m 0)^2 ≤ 7/2-ρ) :
    capGrad d ρ m = (2:ℝ) • frameField d m := by
  unfold capGrad
  rw [ramp_zero ((div_le_iff₀ hρ).mpr (by linarith))]
  simp

/-- Every point is over the exact tube or over one of the straight arms. -/
theorem zone_cases {ρ : ℝ} (hρ' : ρ ≤ 1/16) (m : Hairpin.Ambient d) :
    (m 0)^2 < 7/2-ρ ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 < σ*m 0 := by
  by_cases h : (m 0)^2 < 7/2-ρ
  · exact Or.inl h
  · right
    rcases le_total 0 (m 0) with h0 | h0
    · exact ⟨1,Or.inl rfl,by nlinarith⟩
    · exact ⟨-1,Or.inr rfl,by nlinarith⟩

theorem capGrad_norm_tube {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d} (hm : (m 0)^2 ≤ 7/2-ρ)
    (hlevel : matFun d ρ m = 0) : ‖Hairpin.transverse d m‖ = ρ ∧ ‖capGrad d ρ m‖ = 2*ρ := by
  have hs := matFun_section hρ hm
  rw [hlevel] at hs
  have ht : ‖Hairpin.transverse d m‖ = ρ :=
    (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp (by linarith)
  refine ⟨ht,?_⟩
  rw [capGrad_tube hρ hm,norm_smul,frameField_norm,ht]
  norm_num

theorem capGrad_norm_arm {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) : ‖capGrad d ρ m‖ = ‖fderiv ℝ (model d ρ) (armCoord d m)‖ := by
  rw [capGrad_arm hσ hρ hm,armIsoL_norm hσ,SmoothLevel.norm_scalarGradient]

theorem capGrad_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) {m : Hairpin.Ambient d}
    (hlevel : matFun d ρ m = 0) : 0 < ‖capGrad d ρ m‖ := by
  rcases zone_cases hρ' m with hm | ⟨σ,hσ,hm⟩
  · rw [(capGrad_norm_tube hρ hm.le hlevel).2]; positivity
  · rw [capGrad_norm_arm hσ hρ hm]
    exact lt_of_lt_of_le (by positivity)
      (model_grad_lower d hρ (by rw [←matFun_eq_model]; exact hlevel))

/-- The unit normal of the cap in material coordinates. -/
def capNormal (d : ℕ) (ρ : ℝ) (m : Hairpin.Ambient d) : Hairpin.Ambient d :=
  ‖capGrad d ρ m‖⁻¹ • capGrad d ρ m

theorem capNormal_arm {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) :
    capNormal d ρ m = armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d m)) := by
  rw [capNormal,capGrad_arm hσ hρ hm,armIsoL_norm hσ,SmoothLevel.normal,map_smul]

theorem capNormal_tube {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d} (hm : (m 0)^2 ≤ 7/2-ρ)
    (hlevel : matFun d ρ m = 0) : capNormal d ρ m = ρ⁻¹ • frameField d m := by
  rw [capNormal,(capGrad_norm_tube hρ hm hlevel).2,capGrad_tube hρ hm,smul_smul]
  congr 1
  field_simp

theorem capNormal_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) {m : Hairpin.Ambient d}
    (hlevel : matFun d ρ m = 0) : ‖capNormal d ρ m‖ = 1 := by
  have h := capGrad_pos hρ hρ' hlevel
  rw [capNormal,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h.ne']

/-! ### Derivatives on a straight arm -/

theorem matFun_fderiv (ρ : ℝ) (m w : Hairpin.Ambient d) :
    fderiv ℝ (matFun d ρ) m w =
      fderiv ℝ (model d ρ) (armCoord d m) (fderiv ℝ (armCoord d) m w) := by
  have h : matFun d ρ = model d ρ ∘ armCoord d := funext (matFun_eq_model ρ)
  rw [h,fderiv_comp m ((model_contDiff d ρ).differentiable (by simp) _)
    (armCoord_contDiff.differentiable (by simp) m)]
  rfl

theorem bendChart_fderiv_arm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) (w : Hairpin.Ambient d) :
    fderiv ℝ (Hairpin.bendChart d 0 1) m w = armIsoL d σ (fderiv ℝ (armCoord d) m w) := by
  have hopen : IsOpen {m' : Hairpin.Ambient d | 1 < σ*m' 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have he : Hairpin.bendChart d 0 1 =ᶠ[𝓝 m]
      fun m' => Hairpin.plane d (-3/2) σ + armIsoL d σ (armCoord d m') := by
    filter_upwards [hopen.mem_nhds hm] with m' hm' using bendChart_arm hσ hm'
  have hA : HasFDerivAt (armCoord d) (fderiv ℝ (armCoord d) m) m :=
    (armCoord_contDiff.differentiable (by simp) m).hasFDerivAt
  have h := ((armIsoL d σ).hasFDerivAt.comp m hA).const_add (Hairpin.plane d (-3/2) σ)
  rw [(h.congr_of_eventuallyEq he).fderiv]
  rfl

/-- Tangent vectors are carried orthogonally to the transported gradient. -/
theorem arm_orthogonal {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) (w : Hairpin.Ambient d) :
    ⟪fderiv ℝ (Hairpin.bendChart d 0 1) m w,capGrad d ρ m⟫ = fderiv ℝ (matFun d ρ) m w := by
  rw [bendChart_fderiv_arm hσ hm,capGrad_arm hσ hρ hm,armIsoL_inner hσ,real_inner_comm,
    SmoothLevel.inner_scalarGradient,matFun_fderiv]

theorem arm_normal_fderiv {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) (hlevel : matFun d ρ m = 0) (w : Hairpin.Ambient d) :
    DifferentiableAt ℝ (fun m' => armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d m'))) m ∧
    ‖fderiv ℝ (fun m' => armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d m'))) m w‖ ≤
      48/ρ * ‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖ := by
  have hz : model d ρ (armCoord d m) = 0 := by rw [←matFun_eq_model]; exact hlevel
  have hN := (model_normal_differentiableAt d hρ hz).hasFDerivAt
  have hA : HasFDerivAt (armCoord d) (fderiv ℝ (armCoord d) m) m :=
    (armCoord_contDiff.differentiable (by simp) m).hasFDerivAt
  have h := (armIsoL d σ).hasFDerivAt.comp m (hN.comp m hA)
  refine ⟨h.differentiableAt,?_⟩
  have hfd : fderiv ℝ (fun m' => armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d m'))) m w =
      armIsoL d σ (fderiv ℝ (SmoothLevel.normal (model d ρ)) (armCoord d m)
        (fderiv ℝ (armCoord d) m w)) := by
    have := h.fderiv
    simp only [Function.comp_def] at this
    rw [this]
    rfl
  rw [hfd,armIsoL_norm hσ,bendChart_fderiv_arm hσ hm,armIsoL_norm hσ]
  exact ((fderiv ℝ (SmoothLevel.normal (model d ρ)) (armCoord d m)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (model_normal_fderiv d hρ hz) (norm_nonneg _))

/-! ### Derivatives along the exact tube -/

theorem bendChart_fderiv_tube (m w : Hairpin.Ambient d) :
    fderiv ℝ (Hairpin.bendChart d 0 1) m w =
      (w 0) • deriv (Hairpin.core d 0 1) (m 0) + fderiv ℝ (frameField d) m w := by
  let ax : Hairpin.Ambient d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (d+2))
  have hc0 : HasFDerivAt (Hairpin.core d 0 1)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (Hairpin.core d 0 1) (m 0))) (ax m) :=
    ((Hairpin.core_smooth d 0 1).differentiable (by simp) (m 0)).hasDerivAt.hasFDerivAt
  have hc := hc0.comp m ax.hasFDerivAt
  have hV := (frameField_contDiff.differentiable (by simp) m).hasFDerivAt (f := frameField d)
  have h := hc.add hV
  have he : Hairpin.bendChart d 0 1 = (Hairpin.core d 0 1 ∘ ax) + frameField d := rfl
  rw [he,h.fderiv]
  rfl

theorem frameField_fderiv_self {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : (m 0)^2 < 7/2-ρ) (w : Hairpin.Ambient d) :
    2*⟪fderiv ℝ (frameField d) m w,frameField d m⟫ = fderiv ℝ (matFun d ρ) m w := by
  have hV := (frameField_contDiff.differentiable (by simp) m).hasFDerivAt (f := frameField d)
  have h1 := HasFDerivAt.inner ℝ hV hV
  have h2 : HasFDerivAt (fun m' => matFun d ρ m' + ρ^2) (fderiv ℝ (matFun d ρ) m) m :=
    ((matFun_contDiff ρ).differentiable (by simp) m).hasFDerivAt.add_const _
  have hopen : IsOpen {m' : Hairpin.Ambient d | (m' 0)^2 < 7/2-ρ} :=
    isOpen_lt (by fun_prop) continuous_const
  have he : (fun t => ⟪frameField d t,frameField d t⟫) =ᶠ[𝓝 m] fun m' => matFun d ρ m' + ρ^2 := by
    filter_upwards [hopen.mem_nhds hm] with m' hm'
    rw [real_inner_self_eq_norm_sq,frameField_norm,matFun_section hρ (le_of_lt hm')]
    ring
  have hu := h1.unique (h2.congr_of_eventuallyEq he)
  have ha := congrArg (fun L : Hairpin.Ambient d →L[ℝ] ℝ => L w) hu
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply] at ha
  rw [←ha,real_inner_comm (frameField d m)]
  ring

theorem frameField_fderiv_core (m w : Hairpin.Ambient d) :
    ⟪fderiv ℝ (frameField d) m w,deriv (Hairpin.core d 0 1) (m 0)⟫ +
      (w 0)*⟪frameField d m,deriv (deriv (Hairpin.core d 0 1)) (m 0)⟫ = 0 := by
  have hV := (frameField_contDiff.differentiable (by simp) m).hasFDerivAt (f := frameField d)
  have hsm : ContDiff ℝ ∞ (deriv (Hairpin.core d 0 1)) :=
    (contDiff_infty_iff_deriv.mp (Hairpin.core_smooth d 0 1)).2
  let ax : Hairpin.Ambient d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (d+2))
  have hc0 : HasFDerivAt (deriv (Hairpin.core d 0 1))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (deriv (Hairpin.core d 0 1)) (m 0))) (ax m) :=
    (hsm.differentiable (by simp) (m 0)).hasDerivAt.hasFDerivAt
  have hc := hc0.comp m ax.hasFDerivAt
  have h1 := HasFDerivAt.inner ℝ hV hc
  have he : (fun t => ⟪frameField d t,(deriv (Hairpin.core d 0 1) ∘ ax) t⟫) = fun _ => (0:ℝ) :=
    funext frameField_perp
  rw [he] at h1
  have hu := h1.unique (hasFDerivAt_const (0:ℝ) m)
  have ha := congrArg (fun L : Hairpin.Ambient d →L[ℝ] ℝ => L w) hu
  have hp : ax w = w 0 := rfl
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    ContinuousLinearMap.smulRight_apply,one_apply_eq_self,zero_apply,
    real_inner_smul_right,hp,Function.comp_apply] at ha
  have hax : ax m = m 0 := rfl
  rw [hax] at ha
  linarith

theorem tube_orthogonal {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : (m 0)^2 < 7/2-ρ) (w : Hairpin.Ambient d) :
    ⟪fderiv ℝ (Hairpin.bendChart d 0 1) m w,capGrad d ρ m⟫ = fderiv ℝ (matFun d ρ) m w := by
  rw [bendChart_fderiv_tube,capGrad_tube hρ hm.le,real_inner_smul_right,inner_add_left,
    real_inner_smul_left,real_inner_comm (frameField d m),frameField_perp,
    ←frameField_fderiv_self hρ hm]
  ring

/-- Along the exact tube the frame field varies at most three times as fast
as the surface itself. -/
theorem tube_frame_bound {ρ : ℝ} (h : Thin d ρ) {m : Hairpin.Ambient d}
    (hm : (m 0)^2 < 7/2-ρ) (hlevel : matFun d ρ m = 0) (w : Hairpin.Ambient d) :
    ‖fderiv ℝ (frameField d) m w‖ ≤ 3*‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖ := by
  let c' := deriv (Hairpin.core d 0 1) (m 0)
  let c'' := deriv (deriv (Hairpin.core d 0 1)) (m 0)
  let A := fderiv ℝ (Hairpin.bendChart d 0 1) m w
  let B := fderiv ℝ (frameField d) m w
  have hA : A = (w 0) • c' + B := bendChart_fderiv_tube m w
  have hcore : ⟪B,c'⟫ + (w 0)*⟪frameField d m,c''⟫ = 0 := frameField_fderiv_core m w
  have hm2 : m 0 ∈ Icc (-2:ℝ) 2 := by
    have : (m 0)^2 < 4 := by linarith [h.pos]
    exact ⟨by nlinarith,by nlinarith⟩
  have hV : ‖frameField d m‖ = ρ := by
    rw [frameField_norm]; exact (capGrad_norm_tube h.pos hm.le hlevel).1
  have hcurv := h.curv (m 0) hm2
  have hinner : |⟪frameField d m,c''⟫| ≤ ‖c'‖^2/2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [hV]; exact hcurv)
  have hAc : ⟪A,c'⟫ = (w 0)*(‖c'‖^2-⟪frameField d m,c''⟫) := by
    rw [hA,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith
  have hc'pos : 0 < ‖c'‖ := norm_pos_iff.mpr (Hairpin.core_regular d 0 (by norm_num) (m 0))
  have hlow : |w 0| * (‖c'‖^2/2) ≤ ‖A‖*‖c'‖ := by
    have h1 : |w 0| * (‖c'‖^2/2) ≤ |⟪A,c'⟫| := by
      rw [hAc,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := abs_le.mp hinner
      exact le_trans (by linarith) (le_abs_self _)
    exact h1.trans (abs_real_inner_le_norm _ _)
  have hw0 : |w 0| * ‖c'‖ ≤ 2*‖A‖ := by
    have : |w 0| * ‖c'‖*‖c'‖ ≤ 2*‖A‖*‖c'‖ := by nlinarith
    exact le_of_mul_le_mul_right this hc'pos
  have hB : B = A - (w 0) • c' := by rw [hA]; abel
  calc
    ‖B‖ = ‖A - (w 0) • c'‖ := by rw [hB]
    _ ≤ ‖A‖ + ‖(w 0) • c'‖ := norm_sub_le _ _
    _ = ‖A‖ + |w 0| * ‖c'‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ 3*‖A‖ := by linarith

/-! ### The global normal strip -/

theorem tube_offset {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d} (hm : (m 0)^2 < 7/2-ρ)
    (hlevel : matFun d ρ m = 0) (s : ℝ) :
    Hairpin.bendChart d 0 1 m + s • capNormal d ρ m =
      Hairpin.bendChart d 0 1 (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m) := by
  rw [capNormal_tube hρ hm.le hlevel]
  have h0 : (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m) 0 = m 0 := by
    simp [transverse_zero]
  have ht : Hairpin.transverse d (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m) =
      (1+s/ρ) • Hairpin.transverse d m := by
    rw [transverse_plane_add,transverse_smul,transverse_transverse]
  simp only [Hairpin.bendChart,frameField]
  rw [h0,ht,Hairpin.normalFrame_smul,smul_smul,div_eq_mul_inv]
  module

theorem arm_offset {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hm : 1 < σ*m 0) (s : ℝ) :
    Hairpin.bendChart d 0 1 m + s • capNormal d ρ m =
      Hairpin.plane d (-3/2) σ + armIsoL d σ
        (armCoord d m + s • SmoothLevel.normal (model d ρ) (armCoord d m)) := by
  rw [bendChart_arm hσ hm,capNormal_arm hσ hρ hm,map_add,map_smul,add_assoc]

theorem bendChart_axial_lower (P : Hairpin.Ambient d) :
    2-(P 0)^2-‖Hairpin.transverse d P‖ ≤ Hairpin.bendChart d 0 1 P 0 := by
  have h := PiLp.norm_apply_le (Hairpin.normalFrame (P 0) (Hairpin.transverse d P)) 0
  rw [Hairpin.normalFrame_norm,Real.norm_eq_abs] at h
  have h' := (abs_le.mp h).1
  simp only [Hairpin.bendChart,Hairpin.core,PiLp.add_apply,Hairpin.plane_zero]
  linarith

theorem arm_point_zero (σ : ℝ) (y : Hairpin.Ambient d) :
    (Hairpin.plane d (-3/2) σ + armIsoL d σ y) 0 = -3/2 - y 0 := by
  rw [armIsoL_apply]
  simp only [PiLp.add_apply,Hairpin.plane_zero]
  ring

theorem arm_point_one (σ : ℝ) (y : Hairpin.Ambient d) :
    (Hairpin.plane d (-3/2) σ + armIsoL d σ y) 1 = σ - σ*y 1 := by
  rw [armIsoL_apply]
  simp only [PiLp.add_apply,Hairpin.plane_one]
  ring

/-- Coordinates of an offset point in arm coordinates. -/
theorem arm_offset_bounds {ρ : ℝ} (hρ : 0 < ρ) {m : Hairpin.Ambient d}
    (hlevel : matFun d ρ m = 0) (s : ℝ) :
    (m 0)^2-7/2-|s| ≤ (armCoord d m + s • SmoothLevel.normal (model d ρ) (armCoord d m)) 0 ∧
    |(armCoord d m + s • SmoothLevel.normal (model d ρ) (armCoord d m)) 1| ≤ ρ+|s| := by
  have hz : model d ρ (armCoord d m) = 0 := by rw [←matFun_eq_model]; exact hlevel
  have hn : ‖SmoothLevel.normal (model d ρ) (armCoord d m)‖ = 1 :=
    SmoothLevel.norm_normal _ (lt_of_lt_of_le (by positivity) (model_grad_lower d hρ hz))
  have hc (i : Fin (d+2)) : |(SmoothLevel.normal (model d ρ) (armCoord d m)) i| ≤ 1 := by
    have := PiLp.norm_apply_le (SmoothLevel.normal (model d ρ) (armCoord d m)) i
    rwa [hn,Real.norm_eq_abs] at this
  have h1 : |(armCoord d m) 1| ≤ ρ := by
    have he : (armCoord d m) 1 = (Hairpin.transverse d m) 1 := by
      simp [armCoord]
    rw [he]
    have := PiLp.norm_apply_le (Hairpin.transverse d m) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans (matFun_enclosed hρ hlevel.le).1
  constructor
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,armCoord_zero]
    have := abs_le.mp (hc 0)
    have hs := abs_mul s ((SmoothLevel.normal (model d ρ) (armCoord d m)) 0)
    have hb : |s*(SmoothLevel.normal (model d ρ) (armCoord d m)) 0| ≤ |s| := by
      rw [hs]; exact mul_le_of_le_one_right (abs_nonneg _) (hc 0)
    linarith [(abs_le.mp hb).1]
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have hb : |s*(SmoothLevel.normal (model d ρ) (armCoord d m)) 1| ≤ |s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc 1)
    exact (abs_add_le _ _).trans (add_le_add h1 hb)

private theorem arm_sign {m : Hairpin.Ambient d} (hm : 14/10 < (m 0)^2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 < σ*m 0 := by
  rcases le_total 0 (m 0) with h0 | h0
  · exact ⟨1,Or.inl rfl,by nlinarith⟩
  · exact ⟨-1,Or.inr rfl,by nlinarith⟩

private theorem far_zones {ρ : ℝ} (h : Thin d ρ) {m m' : Hairpin.Ambient d}
    (hm : matFun d ρ m = 0) (hm' : matFun d ρ m' = 0) {s s' : ℝ}
    (hs : |s| < ρ/48) (hs' : |s'| < ρ/48) (h₁ : (m 0)^2 ≤ 14/10) (h₂ : 29/10 ≤ (m' 0)^2) :
    Hairpin.bendChart d 0 1 m + s • capNormal d ρ m ≠
      Hairpin.bendChart d 0 1 m' + s' • capNormal d ρ m' := by
  intro he
  have hρ := h.pos
  have hρ' := h.small
  obtain ⟨σ,hσ,hσm⟩ := arm_sign (m := m') (by linarith)
  rw [tube_offset hρ (by linarith) hm,arm_offset hσ hρ hσm] at he
  have h0 := congrArg (fun z : Hairpin.Ambient d => z 0) he
  simp only [arm_point_zero] at h0
  have hlow := bendChart_axial_lower
    (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m)
  have hP0 : (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m) 0 = m 0 := by
    simp [transverse_zero]
  have hsρ : |s/ρ| < 1/48 := by
    rw [abs_div,abs_of_pos hρ,div_lt_iff₀ hρ]; linarith
  have hfac : 0 < 1+s/ρ ∧ 1+s/ρ < 2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hsρ
    constructor <;> linarith
  have hPt : ‖Hairpin.transverse d (Hairpin.plane d (m 0) 0 + (1+s/ρ) • Hairpin.transverse d m)‖
      ≤ 2*ρ := by
    rw [transverse_plane_add,transverse_smul,transverse_transverse,norm_smul,Real.norm_eq_abs,
      abs_of_pos hfac.1]
    have := (matFun_enclosed hρ hm.le).1
    nlinarith [norm_nonneg (Hairpin.transverse d m)]
  rw [hP0] at hlow
  have hb := (arm_offset_bounds hρ hm' s').1
  linarith

/-- The normal strip of the cap, of radius `ρ/48`, is embedded. -/
theorem cap_tube_injective {ρ : ℝ} (h : Thin d ρ) {m m' : Hairpin.Ambient d}
    (hm : matFun d ρ m = 0) (hm' : matFun d ρ m' = 0) {s s' : ℝ}
    (hs : |s| < ρ/48) (hs' : |s'| < ρ/48)
    (he : Hairpin.bendChart d 0 1 m + s • capNormal d ρ m =
      Hairpin.bendChart d 0 1 m' + s' • capNormal d ρ m') : m = m' ∧ s = s' := by
  have hρ := h.pos
  have hρ' := h.small
  by_cases hA : (m 0)^2 < 29/10 ∧ (m' 0)^2 < 29/10
  · -- both feet over the exact tube
    rw [tube_offset hρ (by linarith [hA.1]) hm,tube_offset hρ (by linarith [hA.2]) hm'] at he
    have hfac (t : ℝ) (ht : |t| < ρ/48) : 0 < 1+t/ρ ∧ 1+t/ρ < 2 := by
      have hsρ : |t/ρ| < 1/48 := by
        rw [abs_div,abs_of_pos hρ,div_lt_iff₀ hρ]; linarith
      obtain ⟨hl,hu⟩ := abs_lt.mp hsρ
      constructor <;> linarith
    have hstrip (n : Hairpin.Ambient d) (hn : matFun d ρ n = 0) (t : ℝ) (ht : |t| < ρ/48) :
        ‖Hairpin.transverse d (Hairpin.plane d (n 0) 0 + (1+t/ρ) • Hairpin.transverse d n)‖
          ≤ 2*ρ := by
      rw [transverse_plane_add,transverse_smul,transverse_transverse,norm_smul,Real.norm_eq_abs,
        abs_of_pos (hfac t ht).1]
      have := (matFun_enclosed hρ hn.le).1
      nlinarith [norm_nonneg (Hairpin.transverse d n),(hfac t ht).2]
    have hP := h.inj (hstrip m hm s hs) (hstrip m' hm' s' hs') he
    have h0 := congrArg (fun z : Hairpin.Ambient d => z 0) hP
    simp only [PiLp.add_apply,PiLp.smul_apply,Hairpin.plane_zero,transverse_zero,smul_eq_mul,
      mul_zero,add_zero] at h0
    have ht := congrArg (Hairpin.transverse d) hP
    simp only [transverse_plane_add,transverse_smul,transverse_transverse] at ht
    have hn1 := (capGrad_norm_tube hρ (by linarith [hA.1]) hm).1
    have hn2 := (capGrad_norm_tube hρ (by linarith [hA.2]) hm').1
    have hnorm := congrArg norm ht
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hfac s hs).1,
      abs_of_pos (hfac s' hs').1,hn1,hn2] at hnorm
    have hss : s/ρ = s'/ρ := by
      have := mul_right_cancel₀ hρ.ne' hnorm
      linarith
    have hs_eq : s = s' := by
      field_simp at hss
      exact hss
    subst hs_eq
    have htt : Hairpin.transverse d m = Hairpin.transverse d m' :=
      smul_right_injective _ (hfac s hs).1.ne' ht
    refine ⟨?_,rfl⟩
    rw [←plane_add_transverse m,←plane_add_transverse m',h0,htt]
  by_cases hB : 14/10 < (m 0)^2 ∧ 14/10 < (m' 0)^2
  · -- both feet over straight arms
    obtain ⟨σ,hσ,hσm⟩ := arm_sign hB.1
    obtain ⟨σ',hσ',hσm'⟩ := arm_sign hB.2
    rw [arm_offset hσ hρ hσm,arm_offset hσ' hρ hσm'] at he
    have hb := (arm_offset_bounds hρ hm s).2
    have hb' := (arm_offset_bounds hρ hm' s').2
    have h1 := congrArg (fun z : Hairpin.Ambient d => z 1) he
    simp only [arm_point_one] at h1
    have hy := abs_le.mp hb
    have hy' := abs_le.mp hb'
    have hsame : σ = σ' := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · rfl
      · exfalso; linarith [hy.2,hy'.2,hy.1,hy'.1]
      · exfalso; linarith [hy.2,hy'.2,hy.1,hy'.1]
      · rfl
    subst hsame
    have hyy := armIsoL_injective hσ (add_left_cancel he)
    have hz : model d ρ (armCoord d m) = 0 := by rw [←matFun_eq_model]; exact hm
    have hz' : model d ρ (armCoord d m') = 0 := by rw [←matFun_eq_model]; exact hm'
    have hinj := model_offset_injOn d hρ
      (show (armCoord d m,s) ∈ {z | model d ρ z = 0} ×ˢ Ioo (-(ρ/48)) (ρ/48) from
        ⟨hz,abs_lt.mp hs⟩)
      (show (armCoord d m',s') ∈ {z | model d ρ z = 0} ×ˢ Ioo (-(ρ/48)) (ρ/48) from
        ⟨hz',abs_lt.mp hs'⟩) hyy
    obtain ⟨hzz,hss⟩ := Prod.mk.inj hinj
    have h0 := congrArg (fun z : Hairpin.Ambient d => z 0) hzz
    simp only [armCoord_zero] at h0
    have htt := congrArg (Hairpin.transverse d) hzz
    rw [transverse_armCoord,transverse_armCoord] at htt
    have hm0 : m 0 = m' 0 := by
      have hmul : (m 0-m' 0)*(m 0+m' 0) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with e | e
      · linarith
      · exfalso
        rcases hσ with rfl | rfl <;> nlinarith
    refine ⟨?_,hss⟩
    rw [←plane_add_transverse m,←plane_add_transverse m',hm0,htt]
  · exfalso
    rcases not_and_or.mp hA with h1 | h1
    · have h2 : (m' 0)^2 ≤ 14/10 := by
        rcases not_and_or.mp hB with h3 | h3
        · linarith [not_lt.mp h1]
        · exact not_lt.mp h3
      exact far_zones h hm' hm hs' hs h2 (not_lt.mp h1) he.symm
    · have h2 : (m 0)^2 ≤ 14/10 := by
        rcases not_and_or.mp hB with h3 | h3
        · exact not_lt.mp h3
        · linarith [not_lt.mp h1]
      exact far_zones h hm hm' hs hs' h2 (not_lt.mp h1) he

/-! ### Tameness of the limiting cap as a smooth disk -/

section Limit
variable {ρ : ℝ} (h : Thin d ρ) (D : SmoothDiskEmbedding (d+2))
  (hD : ∀ x, D.map x = Hairpin.bendChart d 0 1 (radial d h.pos h.small x.val))

/-- The material body as a smooth disk. -/
def bodyDisk : SmoothDiskEmbedding (d+2) :=
  SmoothDiskEmbedding.ofAmbientDiffeomorph (radial d h.pos h.small)

theorem bodyDisk_level (x : RoundBall.Boundary (d+2)) :
    matFun d ρ ((bodyDisk h).boundaryMap x) = 0 := by
  rw [bodyDisk,SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_apply]
  exact (radial_level h.pos h.small x.val).mpr (mem_sphere_zero_iff_norm.mp x.property)

theorem bodyDisk_injective : Function.Injective (bodyDisk h).boundaryMap :=
  (bodyDisk h).boundaryMap_injective

include hD in
theorem limit_boundaryMap (x : RoundBall.Boundary (d+2)) :
    D.boundaryMap x = Hairpin.bendChart d 0 1 ((bodyDisk h).boundaryMap x) := by
  rw [SmoothDiskEmbedding.boundaryMap_apply,hD,SmoothDiskEmbedding.boundaryMap_apply,bodyDisk,
    SmoothDiskEmbedding.ofAmbientDiffeomorph_apply]

include hD in
theorem limit_boundaryDerivative (x : RoundBall.Boundary (d+2))
    (v : TangentSpace (𝓡 (d+2-1)) x) :
    D.toImmersedRegion.boundaryDerivative x v =
      fderiv ℝ (Hairpin.bendChart d 0 1) ((bodyDisk h).boundaryMap x)
        ((bodyDisk h).toImmersedRegion.boundaryDerivative x v) := by
  have hi := ((bodyDisk h).boundaryMap.contMDiff.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt
  have hn := ((Hairpin.smooth_bendChart d 0 1).differentiable (by simp)
    ((bodyDisk h).boundaryMap x)).hasFDerivAt
  have hc := (hn.hasMFDerivAt.comp x hi).mfderiv
  have he : (D.toImmersedRegion.boundaryMap : RoundBall.Boundary (d+2) → Hairpin.Ambient d) =
      Hairpin.bendChart d 0 1 ∘ (bodyDisk h).boundaryMap := funext (limit_boundaryMap h D hD)
  change mfderiv _ _ (D.toImmersedRegion.boundaryMap : RoundBall.Boundary (d+2) → Hairpin.Ambient d) x v = _
  rw [he,hc]
  rfl

theorem bodyDisk_tangent (x : RoundBall.Boundary (d+2)) (v : TangentSpace (𝓡 (d+2-1)) x) :
    fderiv ℝ (matFun d ρ) ((bodyDisk h).boundaryMap x)
      ((bodyDisk h).toImmersedRegion.boundaryDerivative x v) = 0 :=
  (bodyDisk h).boundary_derivative_level_kernel (matFun_contDiff ρ) (bodyDisk_level h) x v

include h in
theorem capNormal_contDiffAt {m : Hairpin.Ambient d} (hm : matFun d ρ m = 0) :
    ContDiffAt ℝ ∞ (capNormal d ρ) m := by
  have hne : capGrad d ρ m ≠ 0 := norm_pos_iff.mp (capGrad_pos h.pos h.small hm)
  have hg := (capGrad_contDiff (d:=d) ρ).contDiffAt (x := m)
  exact ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg

/-- The explicit outward unit normal of the limiting cap. -/
def limitNormal : D.toImmersedRegion.UnitNormal where
  map := ⟨fun x => capNormal d ρ ((bodyDisk h).boundaryMap x),by
    intro x
    exact (capNormal_contDiffAt h (bodyDisk_level h x)).contMDiffAt.comp x
      ((bodyDisk h).boundaryMap.contMDiff x)⟩
  norm_one x := capNormal_norm h.pos h.small (bodyDisk_level h x)
  orthogonal x v := by
    rw [limit_boundaryDerivative h D hD]
    change ⟪_,capNormal d ρ ((bodyDisk h).boundaryMap x)⟫ = 0
    rw [capNormal,real_inner_smul_right]
    have ht := bodyDisk_tangent h x v
    rcases zone_cases h.small ((bodyDisk h).boundaryMap x) with hz | ⟨σ,hσ,hz⟩
    · rw [tube_orthogonal h.pos hz,ht,mul_zero]
    · rw [arm_orthogonal hσ h.pos hz,ht,mul_zero]

/-- A local ambient formula for the normal computes its boundary derivative. -/
theorem limitNormal_derivative (x : RoundBall.Boundary (d+2)) (N : Hairpin.Ambient d → Hairpin.Ambient d)
    (hN : DifferentiableAt ℝ N ((bodyDisk h).boundaryMap x))
    (he : ∀ᶠ x' in 𝓝 x, capNormal d ρ ((bodyDisk h).boundaryMap x') = N ((bodyDisk h).boundaryMap x'))
    (v : TangentSpace (𝓡 (d+2-1)) x) :
    (limitNormal h D hD).derivative x v =
      fderiv ℝ N ((bodyDisk h).boundaryMap x) ((bodyDisk h).toImmersedRegion.boundaryDerivative x v) := by
  have hi := ((bodyDisk h).boundaryMap.contMDiff.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt
  have hc := (hN.hasFDerivAt.hasMFDerivAt.comp x hi).mfderiv
  have he' : ((limitNormal h D hD).map : RoundBall.Boundary (d+2) → Hairpin.Ambient d) =ᶠ[𝓝 x]
      N ∘ (bodyDisk h).boundaryMap := he
  have hm := he'.mfderiv_eq (I := 𝓡 (d+2-1)) (I' := 𝓡 (d+2))
  change mfderiv _ _ ((limitNormal h D hD).map : RoundBall.Boundary (d+2) → Hairpin.Ambient d) x v = _
  rw [hm,hc]
  rfl

theorem limit_curvature : D.toImmersedRegion.CurvatureBound (limitNormal h D hD) (ρ/48) := by
  intro x v
  have hρ := h.pos
  let m := (bodyDisk h).boundaryMap x
  let w := (bodyDisk h).toImmersedRegion.boundaryDerivative x v
  have hlevel : matFun d ρ m = 0 := bodyDisk_level h x
  have hcont : Continuous ((bodyDisk h).boundaryMap : RoundBall.Boundary (d+2) → Hairpin.Ambient d) :=
    (bodyDisk h).boundaryMap.contMDiff.continuous
  rw [limit_boundaryDerivative h D hD]
  rcases zone_cases h.small m with hz | ⟨σ,hσ,hz⟩
  · have hopen : IsOpen {x' : RoundBall.Boundary (d+2) | ((bodyDisk h).boundaryMap x' 0)^2 < 7/2-ρ} :=
      isOpen_lt (by fun_prop) continuous_const
    have he : ∀ᶠ x' in 𝓝 x, capNormal d ρ ((bodyDisk h).boundaryMap x') =
        (fun n => ρ⁻¹ • frameField d n) ((bodyDisk h).boundaryMap x') := by
      filter_upwards [hopen.mem_nhds hz] with x' hx'
      exact capNormal_tube hρ (le_of_lt hx') (bodyDisk_level h x')
    have hdiff : DifferentiableAt ℝ (fun n : Hairpin.Ambient d => ρ⁻¹ • frameField d n) m :=
      ((frameField_contDiff.differentiable (by simp) m).const_smul ρ⁻¹)
    rw [limitNormal_derivative h D hD x _ hdiff he]
    have hfd : fderiv ℝ (fun n : Hairpin.Ambient d => ρ⁻¹ • frameField d n) m w =
        ρ⁻¹ • fderiv ℝ (frameField d) m w := by
      have hV := (frameField_contDiff.differentiable (by simp) m).hasFDerivAt (f := frameField d)
      have hs : HasFDerivAt (fun n : Hairpin.Ambient d => ρ⁻¹ • frameField d n)
          (ρ⁻¹ • fderiv ℝ (frameField d) m) m := hV.const_smul ρ⁻¹
      rw [hs.fderiv]
      rfl
    change ρ/48*‖fderiv ℝ (fun n : Hairpin.Ambient d => ρ⁻¹ • frameField d n) m w‖ ≤
      ‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖
    rw [hfd,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hρ]
    have hb := tube_frame_bound h hz hlevel w
    have hnn := norm_nonneg (fderiv ℝ (Hairpin.bendChart d 0 1) m w)
    calc
      ρ/48*(ρ⁻¹*‖fderiv ℝ (frameField d) m w‖) = ‖fderiv ℝ (frameField d) m w‖/48 := by
        field_simp
      _ ≤ ‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖ := by linarith
  · have hopen : IsOpen {x' : RoundBall.Boundary (d+2) | 1 < σ*((bodyDisk h).boundaryMap x' 0)} :=
      isOpen_lt continuous_const (by fun_prop)
    have he : ∀ᶠ x' in 𝓝 x, capNormal d ρ ((bodyDisk h).boundaryMap x') =
        (fun n => armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d n)))
          ((bodyDisk h).boundaryMap x') := by
      filter_upwards [hopen.mem_nhds hz] with x' hx'
      exact capNormal_arm hσ hρ hx'
    obtain ⟨hdiff,hb⟩ := arm_normal_fderiv hσ hρ hz hlevel w
    rw [limitNormal_derivative h D hD x _ hdiff he]
    change ρ/48*‖fderiv ℝ (fun n => armIsoL d σ (SmoothLevel.normal (model d ρ) (armCoord d n))) m w‖ ≤
      ‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖
    calc
      _ ≤ ρ/48*(48/ρ*‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ‖fderiv ℝ (Hairpin.bendChart d 0 1) m w‖ := by field_simp

theorem limit_tube_injOn :
    InjOn (WorkingCollar.normalTube D.toImmersedRegion (limitNormal h D hD))
      (univ ×ˢ Ioo (-(ρ/48)) (ρ/48)) := by
  rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ he
  change D.boundaryMap x + s • capNormal d ρ ((bodyDisk h).boundaryMap x) =
    D.boundaryMap y + t • capNormal d ρ ((bodyDisk h).boundaryMap y) at he
  rw [limit_boundaryMap h D hD,limit_boundaryMap h D hD] at he
  obtain ⟨hm,hst⟩ := cap_tube_injective h (bodyDisk_level h x) (bodyDisk_level h y)
    (abs_lt.mpr hs) (abs_lt.mpr ht) he
  exact Prod.ext (bodyDisk_injective h hm) hst

include h hD in
/-- The limiting cap is tame at the explicit scale `ρ/48`. -/
theorem limit_isTameBoundary : D.IsTameBoundary (ρ/48) :=
  ⟨by have := h.pos; positivity,limitNormal h D hD,limit_curvature h D hD,limit_tube_injOn h D hD⟩

end Limit

end ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.limit_isTameBoundary,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.cap_tube_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
