import ExtendibilityPaper.SectionNine.WindingTube
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The lateral unit normal of the winding tube and its quantitative
variation, uniformly over all turns of the tube. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.WindingTube
open Hairpin Real Set Metric
open scoped ContDiff RealInnerProductSpace Topology
variable {d : ℕ}

private theorem center_inner_radial (R t u : ℝ) {v : Ambient d} (hv : v 0 = 0) :
    inner ℝ (center d R t) (radial d R u v) = R*v 1*cos (t/R-u/R) := by
  unfold center plane
  simp only [inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
  simp [radial,rotate_zero,rotate_one,hv,cos_sub]
  ring

private theorem center_inner (R t u : ℝ) :
    inner ℝ (center d R t) (center d R u) = R^2*cos (t/R-u/R) := by
  unfold center
  simp only [plane,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  change _ * plane d _ _ 0 + _ * plane d _ _ 1 = _
  simp [cos_sub]
  ring

private theorem center_sub_sq {R : ℝ} (hR : 0 ≤ R) (t u : ℝ) :
    ‖center d R t - center d R u‖^2 = 2*R^2*(1-cos (t/R-u/R)) := by
  rw [norm_sub_sq_real,center_norm hR,center_norm hR,center_inner]
  ring

private theorem relative_inner (R t u : ℝ) {v z : Ambient d} (hv : v 0=0) (hz : z 0=0) :
    inner ℝ (center d R t - center d R u) (radial d R t v - radial d R u z) =
      R*(v 1+z 1)*(1-cos (t/R-u/R)) := by
  simp only [inner_sub_left,inner_sub_right,center_inner_radial _ _ _ hv,
    center_inner_radial _ _ _ hz,sub_self,cos_zero,mul_one]
  rw [show cos (u/R-t/R)=cos (t/R-u/R) by rw [←cos_neg]; congr 1; ring]
  ring

/-- A sharp wall estimate at all lengths. When the core radius is at
least twice the wall radius, the radial unit normals are Lipschitz with
constant at most the inverse wall radius, even on different turns. -/
theorem wall_normal_distance {R w : ℝ} (hw : 0 < w) (hR : 2*w ≤ R)
    (t u : ℝ) {v z : Ambient d} (hv : v 0=0) (hz : z 0=0)
    (hnv : ‖v‖=1) (hnz : ‖z‖=1) :
    w * dist (radial d R t v) (radial d R u z) ≤
      dist (wrap d R (ray d t w v)) (wrap d R (ray d u w z)) := by
  rw [wrap_ray _ _ _ hv,wrap_ray _ _ _ hz,dist_eq_norm,dist_eq_norm]
  have he : (center d R t + w • radial d R t v) - (center d R u + w • radial d R u z) =
      (center d R t - center d R u) + w • (radial d R t v - radial d R u z) := by module
  apply (sq_le_sq₀ (mul_nonneg hw.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [he,norm_add_sq_real,center_sub_sq (by linarith),real_inner_smul_right,
    relative_inner _ _ _ hv hz,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
  have lower (a : Ambient d) (ha : ‖a‖=1) : -1 ≤ a 1 := by
    have h := PiLp.norm_apply_le a 1
    rw [Real.norm_eq_abs,ha] at h
    exact (abs_le.mp h).1
  have hcoef : 0 ≤ R + w*(v 1+z 1) := by
    have : 0 ≤ w*(v 1+z 1+2) := mul_nonneg hw.le (by linarith [lower v hnv, lower z hnz])
    linarith [show w*(v 1+z 1+2)=w*(v 1+z 1)+2*w by ring]
  have hres := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*R) hcoef)
    (sub_nonneg.mpr (cos_le_one (t/R-u/R)))
  linarith only [show 2*R^2*(1-cos (t/R-u/R)) +
      2*(w*(R*(v 1+z 1)*(1-cos (t/R-u/R)))) =
      (2*R*(R+w*(v 1+z 1)))*(1-cos (t/R-u/R)) by ring,hres]


private theorem radial_add (R t : ℝ) (v z : Ambient d) :
    radial d R t (v+z) = radial d R t v + radial d R t z := by
  unfold radial rotatePlane plane
  simp only [PiLp.add_apply]
  module

theorem radial_inner (R t : ℝ) (v z : Ambient d) :
    inner ℝ (radial d R t v) (radial d R t z) = inner ℝ v z := by
  have h := congrArg (fun a : ℝ => a^2) (radial_norm R t (v+z))
  simp only [radial_add,norm_add_sq_real,radial_norm] at h
  linarith

private theorem wall_formula (R t w : ℝ) {v : Ambient d} (hv : v 0=0) :
    wrap d R (ray d t w v) = w • v - plane d 0 (w*v 1) +
      plane d ((R+w*v 1)*cos (t/R)) ((R+w*v 1)*sin (t/R)) := by
  rw [wrap_ray _ _ _ hv]
  unfold center radial rotatePlane plane
  rw [hv]
  module

/-- Physical velocity of a longitudinal material line on the wall. -/
theorem wall_axial_derivative {R : ℝ} (t w : ℝ) {v : Ambient d} (hv : v 0=0) :
    HasDerivAt (fun u => wrap d R (ray d u w v))
      (plane d (-(R+w*v 1)*sin (t/R)/R) ((R+w*v 1)*cos (t/R)/R)) t := by
  simp_rw [wall_formula _ _ _ hv]
  have hd : HasDerivAt (fun u : ℝ => u/R) (1/R) t := (hasDerivAt_id t).div_const R
  have h := (((hd.cos.const_mul (R+w*v 1)).smul_const (EuclideanSpace.single (0:Fin (d+2)) (1:ℝ))).add
      ((hd.sin.const_mul (R+w*v 1)).smul_const (EuclideanSpace.single (1:Fin (d+2)) (1:ℝ)))).const_add
      (w • v - plane d 0 (w*v 1))
  convert h using 1 <;> unfold plane <;> module

/-- The radial unit vector is orthogonal to the actual axial velocity.
Its orthogonality to directions tangent to the transverse sphere follows
from preservation of inner products by the transverse frame. -/
theorem wall_axial_orthogonal (R t w : ℝ) {v : Ambient d} (hv : v 0=0) :
    inner ℝ (radial d R t v)
      (deriv (fun u => wrap d R (ray d u w v)) t) = 0 := by
  rw [(wall_axial_derivative t w hv).deriv]
  unfold plane
  simp [inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right,
    radial,rotate_zero,rotate_one,hv]
  ring


/-- Along every differentiable wall trajectory the variation of the unit
normal is bounded by the physical speed divided by the wall radius. -/
theorem wall_curvature {R w a : ℝ} (hw : 0 < w) (hR : 2*w ≤ R)
    (t : ℝ → ℝ) (v : ℝ → Ambient d) (hv : ∀s, v s 0=0) (hn : ∀s, ‖v s‖=1)
    {dn dp : Ambient d} (hN : HasDerivAt (fun s => radial d R (t s) (v s)) dn a)
    (hP : HasDerivAt (fun s => wrap d R (ray d (t s) w (v s))) dp a) :
    w * ‖dn‖ ≤ ‖dp‖ := by
  apply le_of_tendsto_of_tendsto' (hN.tendsto_slope.norm.const_mul w) hP.tendsto_slope.norm
  intro b
  simp only [slope, vsub_eq_sub, norm_smul]
  have h := wall_normal_distance hw hR (t b) (t a) (hv b) (hv a) (hn b) (hn a)
  rw [dist_eq_norm,dist_eq_norm] at h
  simpa only [mul_left_comm w] using (mul_le_mul_of_nonneg_left h (norm_nonneg ((b-a)⁻¹)))

end ExtendibilityPaper.SectionNine.WindingTube
