import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Concrete coordinate tents on a round sphere

Each tent is linear in the norm of the tangent-plane coordinate on the
northern hemisphere and zero on the other hemisphere. The resulting
function is globally 1-Lipschitz in the actual ambient chord metric.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundSphere

abbrev Sphere (d : ℕ) (S : ℝ) := Metric.sphere (0 : Ambient d) S

variable {d : ℕ} {S : ℝ}

theorem norm_eq_radius (x : Sphere d S) : ‖(x : Ambient d)‖ = S :=
  mem_sphere_zero_iff_norm.mp x.property

/-- The radial outward unit normal at the chosen center. -/
def unitNormal (_hS : 0 < S) (y : Sphere d S) : Ambient d := S⁻¹ • (y : Ambient d)

theorem norm_unitNormal (hS : 0 < S) (y : Sphere d S) : ‖unitNormal hS y‖ = 1 := by
  simp only [unitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hS,
    norm_eq_radius, inv_mul_cancel₀ hS.ne']

theorem radius_smul_unitNormal (hS : 0 < S) (y : Sphere d S) :
    S • unitNormal hS y = (y : Ambient d) := by
  simp only [unitNormal, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]

/-- Actual orthogonal tangent-plane coordinates. -/
def projection (hS : 0 < S) (y : Sphere d S) : Ambient d →L[ℝ] normalHyperplane (unitNormal hS y) :=
  projectionToHyperplane (unitNormal hS y) (norm_unitNormal hS y)

def height (hS : 0 < S) (y x : Sphere d S) : ℝ := inner ℝ (unitNormal hS y) (x : Ambient d)

theorem height_center (hS : 0 < S) (y : Sphere d S) : height hS y y = S := by
  unfold height
  rw [← radius_smul_unitNormal hS y, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_unitNormal]
  ring

theorem projection_center (hS : 0 < S) (y : Sphere d S) : projection hS y y.val = 0 := by
  apply Subtype.ext
  change y.val - height hS y y • unitNormal hS y = 0
  rw [height_center, radius_smul_unitNormal, sub_self]

theorem projection_norm_le_dist (hS : 0 < S) (y x : Sphere d S) :
    ‖projection hS y x.val‖ ≤ dist x y := by
  have h := projectionToHyperplane_norm_le (unitNormal hS y) (norm_unitNormal hS y) (x.val-y.val)
  change ‖projection hS y (x.val-y.val)‖ ≤ ‖x.val-y.val‖ at h
  simpa only [map_sub, projection_center, sub_zero, Subtype.dist_eq, dist_eq_norm] using h

theorem projection_dist_le (hS : 0 < S) (y x z : Sphere d S) :
    dist (projection hS y x.val) (projection hS y z.val) ≤ dist x z := by
  have h := projectionToHyperplane_norm_le (unitNormal hS y) (norm_unitNormal hS y) (x.val-z.val)
  simpa only [projection, map_sub, Subtype.dist_eq, dist_eq_norm] using h

theorem height_abs_sub_le_dist (hS : 0 < S) (y x z : Sphere d S) :
    |height hS y x-height hS y z| ≤ dist x z := by
  have h := abs_real_inner_le_norm (unitNormal hS y) (x.val-z.val)
  simpa only [inner_sub_right, norm_unitNormal, one_mul, Subtype.dist_eq, dist_eq_norm, height] using h

theorem height_le_radius (hS : 0 < S) (y x : Sphere d S) : height hS y x ≤ S := by
  exact (le_abs_self _).trans (by
    simpa only [height, norm_unitNormal, norm_eq_radius, one_mul] using
      abs_real_inner_le_norm (unitNormal hS y) x.val)

theorem radius_le_projection_add_height (hS : 0 < S) (y x : Sphere d S)
    (hx : 0 ≤ height hS y x) : S ≤ ‖projection hS y x.val‖ + height hS y x := by
  have he : (projection hS y x.val : Ambient d) + height hS y x • unitNormal hS y = x.val := by
    change (x.val-height hS y x • unitNormal hS y) + height hS y x • unitNormal hS y = x.val
    exact sub_add_cancel _ _
  have h := norm_add_le (projection hS y x.val : Ambient d) (height hS y x • unitNormal hS y)
  rw [he, norm_eq_radius, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx,
    norm_unitNormal, mul_one] at h
  exact h

/-- Coordinate tent on the positive hemisphere, zero elsewhere. -/
def tent (hS : 0 < S) (y : Sphere d S) (s : ℝ) (x : Sphere d S) : ℝ :=
  if 0 < height hS y x then max 0 (s-‖projection hS y x.val‖) else 0

theorem tent_nonneg (hS : 0 < S) (y : Sphere d S) (s : ℝ) (x : Sphere d S) :
    0 ≤ tent hS y s x := by
  unfold tent
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem tent_le (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hs : 0 ≤ s) (x : Sphere d S) :
    tent hS y s x ≤ s := by
  unfold tent
  split_ifs
  · exact max_le hs (sub_le_self _ (norm_nonneg _))
  · exact hs

theorem tent_center (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hs : 0 ≤ s) :
    tent hS y s y = s := by
  simp only [tent, height_center, ite_eq_left hS, projection_center, norm_zero, sub_zero,
    max_eq_right hs]

theorem tent_pos_iff (hS : 0 < S) (y : Sphere d S) (s : ℝ) (x : Sphere d S) :
    0 < tent hS y s x ↔ 0 < height hS y x ∧ ‖projection hS y x.val‖ < s := by
  by_cases hx : 0 < height hS y x
  · simp [tent, hx, lt_max_iff, sub_pos]
  · simp [tent, hx]

/-- A positive tent lies within chord distance `2s` of its center. -/
theorem dist_lt_two_mul_of_tent_pos (hS : 0 < S) (y : Sphere d S) {s : ℝ} {x : Sphere d S}
    (hx : 0 < tent hS y s x) : dist x y < 2*s := by
  obtain ⟨hheight, hprojection⟩ := (tent_pos_iff hS y s x).mp hx
  have hlow := radius_le_projection_add_height hS y x hheight.le
  have hhigh := height_le_radius hS y x
  have he : x.val-y.val = (projection hS y x.val : Ambient d) +
      (height hS y x-S) • unitNormal hS y := by
    change x.val-y.val = (x.val-height hS y x • unitNormal hS y) +
      (height hS y x-S) • unitNormal hS y
    rw [sub_smul, radius_smul_unitNormal]
    abel
  have htri := norm_add_le (projection hS y x.val : Ambient d)
    ((height hS y x-S) • unitNormal hS y)
  rw [← he, norm_smul, Real.norm_eq_abs, norm_unitNormal, mul_one,
    abs_of_nonpos (by linarith : height hS y x-S ≤ 0)] at htri
  simp only [Submodule.norm_coe] at htri
  change ‖x.val-y.val‖ < 2*s
  linarith

theorem tent_eq_zero_of_two_mul_le_dist (hS : 0 < S) (y : Sphere d S) {s : ℝ}
    (x : Sphere d S) (hx : 2*s ≤ dist x y) : tent hS y s x = 0 := by
  apply le_antisymm _ (tent_nonneg hS y s x)
  exact le_of_not_gt (fun h ↦ (dist_lt_two_mul_of_tent_pos hS y h).not_ge hx)

/-- Vanishing on the opposite hemisphere costs at most the vertical
distance; this controls the seam of the piecewise definition. -/
theorem tent_le_height (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hsS : s ≤ S)
    {x : Sphere d S} (hx : 0 < height hS y x) : tent hS y s x ≤ height hS y x := by
  rw [tent, ite_eq_left hx]
  apply max_le hx.le
  linarith [radius_le_projection_add_height hS y x hx.le]

theorem tent_abs_sub_le_dist (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hsS : s ≤ S)
    (x z : Sphere d S) : |tent hS y s x-tent hS y s z| ≤ dist x z := by
  by_cases hx : 0 < height hS y x <;> by_cases hz : 0 < height hS y z
  · rw [tent, ite_eq_left hx, tent, ite_eq_left hz]
    have h := abs_max_sub_max_le_abs (s-‖projection hS y x.val‖) (s-‖projection hS y z.val‖) 0
    have hnorm := (abs_norm_sub_norm_le (projection hS y x.val) (projection hS y z.val)).trans
      (by simpa only [dist_eq_norm] using projection_dist_le hS y x z)
    have he : (s-‖projection hS y x.val‖)-(s-‖projection hS y z.val‖) =
        -(‖projection hS y x.val‖-‖projection hS y z.val‖) := by ring
    simpa only [max_comm, he, abs_neg] using h.trans (by rw [he, abs_neg]; exact hnorm)
  · have hheight := (abs_le.mp (height_abs_sub_le_dist hS y x z)).2
    have ht := tent_le_height hS y hsS hx
    have hz' : tent hS y s z = 0 := by simp only [tent, ite_eq_right hz]
    rw [hz', sub_zero, abs_of_nonneg (tent_nonneg hS y s x)]
    linarith
  · have hheight := (abs_le.mp (height_abs_sub_le_dist hS y x z)).1
    have ht := tent_le_height hS y hsS hz
    have hx' : tent hS y s x = 0 := by simp only [tent, ite_eq_right hx]
    rw [hx', zero_sub, abs_neg, abs_of_nonneg (tent_nonneg hS y s z)]
    linarith
  · simp only [tent, ite_eq_right hx, ite_eq_right hz, sub_self, abs_zero, dist_nonneg]

theorem tent_lipschitzWith (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hsS : s ≤ S) :
    LipschitzWith 1 (tent hS y s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using tent_abs_sub_le_dist hS y hsS x z

theorem continuous_tent (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hsS : s ≤ S) :
    Continuous (tent hS y s) := (tent_lipschitzWith hS y hsS).continuous

/-- Covering by half-radius chord balls keeps each chosen tent at least
half its maximum height. -/
theorem half_le_tent_of_dist_le_half (hS : 0 < S) (y : Sphere d S) {s : ℝ}
    (_hs : 0 ≤ s) (hsS : s ≤ S/5) (x : Sphere d S) (hx : dist x y ≤ s/2) :
    s/2 ≤ tent hS y s x := by
  have hheight := (abs_le.mp (height_abs_sub_le_dist hS y x y)).1
  rw [height_center] at hheight
  have hnorth : 0 < height hS y x := by linarith
  rw [tent, ite_eq_left hnorth]
  have hp := projection_norm_le_dist hS y x
  exact (by linarith : s/2 ≤ s-‖projection hS y x.val‖).trans (le_max_right _ _)

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_nonneg,
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_center,
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_pos_iff,
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_eq_zero_of_two_mul_le_dist,
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_lipschitzWith,
      ``ExtendibilityPaper.Geometry.RoundSphere.half_le_tent_of_dist_le_half] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
