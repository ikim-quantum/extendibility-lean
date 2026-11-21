import ExtendibilityPaper.SectionNine.NormalHairpin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth orthogonal frame for the physical hairpin. The transverse
material disk parametrizes the actual Euclidean normal disk at every point
of the bend and on both straight arms. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin
open Real Set Metric
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}

def rotatePlane (a b : ℝ) (x : Ambient d) : Ambient d :=
  x + plane d ((a-1)*x 0-b*x 1) (b*x 0+(a-1)*x 1)

theorem rotate_zero (a b : ℝ) (x : Ambient d) :
    rotatePlane a b x 0 = a*x 0-b*x 1 := by simp [rotatePlane]; ring
theorem rotate_one (a b : ℝ) (x : Ambient d) :
    rotatePlane a b x 1 = b*x 0+a*x 1 := by simp [rotatePlane]; ring

private theorem rotate_inverse {a b : ℝ} (h : a^2+b^2=1) (x : Ambient d) :
    rotatePlane a (-b) (rotatePlane a b x) = x := by
  unfold rotatePlane at *
  change (x + _) + plane d ((a-1)*(rotatePlane a b x 0)-(-b)*(rotatePlane a b x 1))
    ((-b)*(rotatePlane a b x 0)+(a-1)*(rotatePlane a b x 1)) = x
  rw [rotate_zero,rotate_one]
  have hadd (u v w z : ℝ) : plane d u v + plane d w z = plane d (u+w) (v+z) := by
    unfold plane
    module
  rw [add_assoc,hadd]
  have h₀ : (a-1)*x 0-b*x 1 + ((a-1)*(a*x 0-b*x 1) - -b*(b*x 0+a*x 1)) = 0 := by
    nlinarith only [congrArg (fun z : ℝ => z*x 0) h]
  have h₁ : b*x 0+(a-1)*x 1 + (-b*(a*x 0-b*x 1)+(a-1)*(b*x 0+a*x 1)) = 0 := by
    nlinarith only [congrArg (fun z : ℝ => z*x 1) h]
  rw [h₀,h₁]
  simp [plane]

theorem plane_norm_sq (a b : ℝ) :
    ‖plane d a b‖^2 = a^2+b^2 := by
  simp [plane,norm_add_sq_real,real_inner_smul_right,
    EuclideanSpace.inner_single_right,norm_smul,Real.norm_eq_abs,sq_abs]

theorem rotate_norm {a b : ℝ} (h : a^2+b^2=1) (x : Ambient d) :
    ‖rotatePlane a b x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rotatePlane,norm_add_sq_real,plane_norm_sq]
  simp only [plane,inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
  simp
  nlinarith only [congrArg (fun z : ℝ => z*((x 0)^2+(x 1)^2)) h]

theorem core_velocity (d : ℕ) (L r v : ℝ) :
    deriv (core d L r) v = plane d (-2*r*v) (r*deriv height v) := by
  have hh := (height_smooth.differentiable (by norm_num)).differentiableAt (x := v) |>.hasDerivAt
  have hx : HasDerivAt (fun u : ℝ => L+r*(2-u^2)) (-2*r*v) v := by
    convert (((hasDerivAt_id v).pow 2).const_sub 2 |>.const_mul r |>.const_add L) using 1 <;> simp [id,Pi.pow_apply]
    ring
  exact ((hx.smul_const _).add ((hh.const_mul r).smul_const _) : HasDerivAt (core d L r) _ v).deriv

def speed (v : ℝ) := √((-2*v)^2+(deriv height v)^2)

private theorem speed_pos (v : ℝ) : 0 < speed v := by
  apply Real.sqrt_pos.2
  by_contra! h
  have h₁ : -2*v=0 := by nlinarith [sq_nonneg (deriv height v),sq_nonneg (-2*v)]
  have h₂ : deriv height v=0 := by nlinarith [sq_nonneg (-2*v),sq_nonneg (deriv height v)]
  apply core_regular 0 0 (by norm_num : (0:ℝ)<1) v
  rw [core_velocity]
  simp [h₁,h₂,plane]

def axisCos (v : ℝ) := (-2*v)/speed v
def axisSin (v : ℝ) := deriv height v/speed v

private theorem frame_unit (v : ℝ) : (axisCos v)^2+(axisSin v)^2=1 := by
  have h := Real.sq_sqrt (show 0 ≤ (-2*v)^2+(deriv height v)^2 by positivity)
  unfold axisCos axisSin
  field_simp [(speed_pos v).ne']
  change _ = (√(_))^2
  linarith

private theorem smooth_speed : ContDiff ℝ ∞ speed := by
  have hs : ContDiff ℝ ∞ (deriv height) := (contDiff_infty_iff_deriv.mp height_smooth).2
  apply ContDiff.sqrt (f := fun v : ℝ => (-2*v)^2+(deriv height v)^2) (by fun_prop)
  intro v
  exact (Real.sqrt_pos.mp (speed_pos v)).ne'

/-- Rotate the axial unit vector to the positive core tangent. -/
def normalFrame (v : ℝ) (x : Ambient d) := rotatePlane (axisCos v) (axisSin v) x

theorem smooth_normalFrame : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => normalFrame p.1 p.2) := by
  have h₁ : ContDiff ℝ ∞ axisCos := ContDiff.div (by fun_prop) smooth_speed (fun t => (speed_pos t).ne')
  have hd : ContDiff ℝ ∞ (deriv height) := (contDiff_infty_iff_deriv.mp height_smooth).2
  have h₂ : ContDiff ℝ ∞ axisSin := hd.div smooth_speed (fun t => (speed_pos t).ne')
  unfold normalFrame rotatePlane plane
  fun_prop

theorem normalFrame_norm (v : ℝ) (x : Ambient d) : ‖normalFrame v x‖ = ‖x‖ :=
  rotate_norm (frame_unit v) x

theorem normalFrame_coordinates (L r v : ℝ) (x : Ambient d) :
    ⟪normalFrame v x,deriv (core d L r) v⟫ = r*speed v*(x 0) := by
  rw [core_velocity]
  simp only [plane,inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right,
    normalFrame,rotate_zero,rotate_one]
  have h := Real.sq_sqrt (show 0 ≤ (-2*v)^2+(deriv height v)^2 by positivity)
  change (speed v)^2 = _ at h
  simp
  unfold axisCos axisSin
  field_simp [(speed_pos v).ne']
  nlinarith [congrArg (fun u : ℝ => u*(r*(x 0))) h]

theorem normalFrame_smul (v a : ℝ) (x : Ambient d) :
    normalFrame v (a • x) = a • normalFrame v x := by
  unfold normalFrame rotatePlane plane
  simp only [PiLp.smul_apply,smul_eq_mul,smul_add,smul_smul]
  module

theorem normalFrame_injective (v : ℝ) : Function.Injective (normalFrame (d:=d) v) := by
  intro x y h
  exact (rotate_inverse (frame_unit v) x).symm.trans
    ((congrArg (rotatePlane (axisCos v) (-axisSin v)) h).trans (rotate_inverse (frame_unit v) y))

theorem normalFrame_disk (d : ℕ) (L : ℝ) {r : ℝ} (hr : 0 < r) (v w : ℝ) :
    normalFrame v '' {x : Ambient d | x 0 = 0 ∧ ‖x‖ ≤ w} =
      {n | ‖n‖ ≤ w ∧ ⟪n,deriv (core d L r) v⟫ = 0} := by
  ext n
  constructor
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    exact ⟨(normalFrame_norm v x) ▸ hw,by rw [normalFrame_coordinates,hx,mul_zero]⟩
  · rintro ⟨hw,hn⟩
    let x := rotatePlane (axisCos v) (-axisSin v) n
    have hunit : (axisCos v)^2+(-axisSin v)^2=1 := by simpa using frame_unit v
    have he : normalFrame v x = n := by simpa [normalFrame,x] using rotate_inverse hunit n
    have hc := normalFrame_coordinates L r v x
    rw [he,hn] at hc
    refine ⟨x,⟨?_,(rotate_norm hunit n).trans_le hw⟩,he⟩
    exact (mul_eq_zero.mp hc.symm).resolve_left (mul_pos hr (speed_pos v)).ne'

end ExtendibilityPaper.SectionNine.Hairpin
