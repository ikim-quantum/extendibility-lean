import ExtendibilityPaper.SectionNine.ShorteningNormalFrame
import ExtendibilityPaper.SectionNine.ElongationCaps
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The winding tube in the finite-patch remark of Section 9.4. Axial
length is measured in the material source. Distinct turns may have the
same physical image. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.WindingTube
open Hairpin Real Set Metric
open scoped ContDiff Topology
variable {d : ℕ}

private def coords (d : ℕ) : Ambient d →L[ℝ] ℝ × ℝ :=
  (PiLp.proj 2 (fun _ : Fin (d+2) => ℝ) 0).prod (PiLp.proj 2 (fun _ : Fin (d+2) => ℝ) 1)
private def embed (d : ℕ) : (ℝ × ℝ) →L[ℝ] Ambient d :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
private def tailMap (d : ℕ) := ContinuousLinearMap.id ℝ (Ambient d) - (embed d).comp (coords d)
private def polarVelocity (d : ℕ) (R : ℝ) : Ambient d →L[ℝ] ℝ × ℝ :=
  (PiLp.proj 2 (fun _ : Fin (d+2) => ℝ) 1).prod (R⁻¹ • PiLp.proj 2 (fun _ : Fin (d+2) => ℝ) 0)
private theorem coords_embed (v : ℝ × ℝ) : coords d (embed d v) = v := by
  change (plane d v.1 v.2 0, plane d v.1 v.2 1) = v
  simp
private theorem coords_tail (x : Ambient d) : coords d (tailMap d x) = 0 := by
  change coords d (x - embed d (coords d x)) = 0
  rw [map_sub, coords_embed, sub_self]

def center (d : ℕ) (R t : ℝ) : Ambient d := plane d (R*cos (t/R)) (R*sin (t/R))

def wrap (d : ℕ) (R : ℝ) (x : Ambient d) : Ambient d :=
  tailMap d x + embed d (polarCoord.symm ((R,0) + polarVelocity d R x))

private theorem formula (R : ℝ) (x : Ambient d) : wrap d R x =
    x - plane d (x 0) (x 1) +
    plane d ((R+x 1)*cos (x 0/R)) ((R+x 1)*sin (x 0/R)) := by
  change _ + plane d (_ * cos (0 + R⁻¹*x 0)) (_ * sin (0 + R⁻¹*x 0)) = _
  simp [div_eq_inv_mul]
  rfl

@[fun_prop] theorem smooth (d : ℕ) (R : ℝ) : ContDiff ℝ ∞ (wrap d R) := by
  have eq := funext (formula (d:=d) R)
  rw [eq]
  unfold plane
  fun_prop

/-- At each axial parameter the displacement from the center is an
orthogonal image of the whole material transverse disk. -/
theorem normal_coordinates (R : ℝ) (x : Ambient d) :
    wrap d R x = center d R (x 0) + rotatePlane (sin (x 0/R)) (-cos (x 0/R)) (transverse d x) := by
  rw [formula]
  unfold center rotatePlane transverse
  simp only [PiLp.sub_apply, plane_zero, plane_one, sub_self, sub_zero,
    mul_zero, zero_sub, zero_add, neg_mul, neg_neg]
  unfold plane
  module

theorem center_norm {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : ‖center d R t‖ = R := by
  apply (sq_eq_sq₀ (norm_nonneg _) hR).mp
  rw [center, plane_norm_sq, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem dist_center (R : ℝ) (x : Ambient d) : dist (wrap d R x) (center d R (x 0)) = ‖transverse d x‖ := by
  rw [normal_coordinates, dist_eq_norm, add_sub_cancel_left, rotate_norm]
  simpa only [neg_sq] using sin_sq_add_cos_sq (x 0/R)

/-- One physical closed ball suffices for the entire tube, independently
of its axial length, with the original Euclidean transverse width. -/
theorem bounded_image {R w : ℝ} (hR : 0 ≤ R) (x : Ambient d) (hx : ‖transverse d x‖ ≤ w) :
    wrap d R x ∈ closedBall 0 (R+w) := by
  apply (dist_triangle _ (center d R (x 0)) 0).trans
  rw [dist_center, dist_zero_right, center_norm hR]
  linarith

/-- Full rank of the physical map everywhere in the strip of positive
polar radius. The angular coordinate may pass through any number of turns. -/
theorem derivative_injective {R : ℝ} (hR : 0 < R) (x : Ambient d) (hx : 0 < R+x 1) :
    Function.Injective (fderiv ℝ (wrap d R) x) := by
  let v := polarVelocity d R
  let u : ℝ × ℝ := (R,0) + v x
  let P := fderivPolarCoordSymm u
  have hf : HasFDerivAt (wrap d R) (tailMap d + (embed d).comp (P.comp v)) x :=
    (tailMap d).hasFDerivAt.add ((embed d).hasFDerivAt.comp x
      ((hasFDerivAt_polarCoord_symm u).comp x (v.hasFDerivAt.const_add (R,0))))
  have hp : Function.Injective P := by
    have hu : IsUnit P.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).2 (by
      apply isUnit_iff_ne_zero.mpr
      exact (det_fderivPolarCoordSymm u).trans_ne hx.ne')
    exact ((Module.End.isUnit_iff _).mp hu).1
  rw [hf.fderiv]
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro z hz
  change tailMap d z + embed d (P (v z)) = 0 at hz
  have h := congrArg (coords d) hz
  rw [map_add, coords_tail, coords_embed, zero_add, map_zero] at h
  have hv : v z = 0 := hp (h.trans P.map_zero.symm)
  have hz₀ : z 0 = 0 := by
    have := congrArg Prod.snd hv
    change R⁻¹*z 0 = 0 at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hR.ne')
  have hz₁ : z 1 = 0 := congrArg Prod.fst hv
  have hc : coords d z = 0 := Prod.ext hz₀ hz₁
  change z - embed d (coords d z) + embed d (P (v z)) = 0 at hz
  simpa [hv,hc] using hz


/-- The same immersion works on every material interval at fixed width. -/
theorem immersed_strip {R w : ℝ} (hw : 0 ≤ w) (h : w < R) :
    ContDiff ℝ ∞ (wrap d R) ∧
    ∀ x : Ambient d, ‖transverse d x‖ ≤ w →
      Function.Injective (fderiv ℝ (wrap d R) x) ∧
      wrap d R x ∈ closedBall 0 (R+w) := by
  refine ⟨smooth _ _,fun x hx => ⟨derivative_injective (hw.trans_lt h) x ?_,
    bounded_image (hw.trans h.le) x hx⟩⟩
  have hc : |x 1| ≤ ‖transverse d x‖ := by
    simpa [transverse,Real.norm_eq_abs] using PiLp.norm_apply_le (transverse d x) 1
  linarith [neg_abs_le (x 1)]

/-- After one full turn every transverse material point returns to the
same physical point. The axial coordinate in the material increases. -/
theorem full_turn {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    wrap d R (x + plane d (2*π*R) 0) = wrap d R x := by
  have ht : (x 0 + 2*π*R)/R = x 0/R + 2*π := by field_simp
  rw [formula,formula]
  simp only [PiLp.add_apply,plane_zero,plane_one,add_zero,ht,cos_add_two_pi,sin_add_two_pi]
  unfold plane
  module


/-- A transverse ray in the material has a fixed physical direction at
each axial parameter. Its radius is genuine Euclidean distance. -/
def ray (d : ℕ) (t s : ℝ) (v : Ambient d) := plane d t 0 + s • v

private theorem ray_axis (t s : ℝ) {v : Ambient d} (hv : v 0 = 0) :
    ray d t s v 0 = t := by simp [ray,hv]

private theorem ray_transverse (t s : ℝ) {v : Ambient d} (hv : v 0 = 0) :
    transverse d (ray d t s v) = s • v := by
  unfold transverse
  rw [ray_axis _ _ hv]
  simp [ray]

def radial (d : ℕ) (R t : ℝ) (v : Ambient d) :=
  rotatePlane (sin (t/R)) (-cos (t/R)) v

theorem radial_norm (R t : ℝ) (v : Ambient d) : ‖radial d R t v‖ = ‖v‖ :=
  rotate_norm (by simpa only [neg_sq] using sin_sq_add_cos_sq (t/R)) _

theorem wrap_ray (R t s : ℝ) {v : Ambient d} (hv : v 0 = 0) :
    wrap d R (ray d t s v) = center d R t + s • radial d R t v := by
  rw [normal_coordinates,ray_axis _ _ hv,ray_transverse _ _ hv]
  unfold radial rotatePlane
  simp only [PiLp.smul_apply,smul_eq_mul]
  unfold plane
  module

/-- Inward displacement by a distance below the wall radius is injective
in material coordinates, including over multiple physical turns. -/
theorem ray_injective {t t' s s' : ℝ} {v v' : Ambient d} (hs : 0 < s) (hs' : 0 < s')
    (hv : v 0 = 0) (hv' : v' 0 = 0) (hn : ‖v‖ = 1) (hn' : ‖v'‖ = 1)
    (he : ray d t s v = ray d t' s' v') : t = t' ∧ s = s' ∧ v = v' := by
  have ht := congrArg (fun z : Ambient d => z 0) he
  change ray d t s v 0 = ray d t' s' v' 0 at ht
  rw [ray_axis _ _ hv,ray_axis _ _ hv'] at ht
  have htrans := congrArg (transverse d) he
  rw [ray_transverse _ _ hv,ray_transverse _ _ hv'] at htrans
  have hnorm := congrArg norm htrans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hs',hn,hn',mul_one] at hnorm
  subst s'
  exact ⟨ht,rfl,(smul_right_injective _ hs.ne') htrans⟩

end ExtendibilityPaper.SectionNine.WindingTube
