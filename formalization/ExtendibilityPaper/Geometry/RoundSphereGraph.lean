import ExtendibilityPaper.Geometry.RoundSphereTents
import ExtendibilityPaper.Geometry.RoundBallGraphEstimates

/-!
# Actual graph coordinates for a round source sphere

The northern square-root graph is a map into the radius-S sphere itself.
Its tangent projection is exactly its parameter, and every positive tent
is supported on precisely the corresponding open graph disk.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S : ℝ}

def capMap (hS : 0 < S) (y : Sphere d S)
    (v : normalHyperplane (unitNormal hS y)) : Sphere d S :=
  if hv : ‖v‖ ≤ S then
    ⟨RoundBallGraph.spherePoint S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ
      (unitNormal hS y) v, mem_sphere_zero_iff_norm.mpr
        (RoundBallGraph.spherePoint_norm hS.le _ (norm_unitNormal hS y)
          (fun w => Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property) hv)⟩
  else y

theorem capMap_coe (hS : 0 < S) (y : Sphere d S)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ ≤ S) :
    (capMap hS y v : Ambient d) =
      normalFrame (unitNormal hS y) (norm_unitNormal hS y) (v,RoundBallGraph.capRoot S v) := by
  simp only [capMap,dite_eq_left hv]
  rfl

theorem projection_capMap (hS : 0 < S) (y : Sphere d S)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ ≤ S) :
    projection hS y (capMap hS y v) = v := by
  rw [capMap_coe hS y hv]
  exact projectionToHyperplane_normalFrame _ _ _

theorem height_capMap (hS : 0 < S) (y : Sphere d S)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ ≤ S) :
    height hS y (capMap hS y v) = RoundBallGraph.capRoot S v := by
  unfold height
  rw [capMap_coe hS y hv]
  exact inner_normalFrame _ _ _

theorem capMap_zero (hS : 0 < S) (y : Sphere d S) : capMap hS y 0 = y := by
  apply Subtype.ext
  rw [capMap_coe hS y (by simp [hS.le])]
  simp only [normalFrame_apply, Submodule.coe_zero, zero_add,
    RoundBallGraph.capRoot, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Real.sqrt_sq hS.le, radius_smul_unitNormal]

theorem capRoot_projection_eq_height (hS : 0 < S) (y x : Sphere d S)
    (hx : 0 ≤ height hS y x) :
    RoundBallGraph.capRoot S (projection hS y x) = height hS y x := by
  have hproj : ‖projection hS y x‖ ≤ S := by
    simpa only [projection, norm_eq_radius] using
      projectionToHyperplane_norm_le (unitNormal hS y) (norm_unitNormal hS y) x.val
  have hsq := RoundBallGraph.capRoot_sq hS.le hproj
  have horth : inner ℝ (projection hS y x : Ambient d) (unitNormal hS y) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (projection hS y x).property
  have hdecomp : (projection hS y x : Ambient d) + height hS y x • unitNormal hS y = x.val := by
    change (x.val-height hS y x • unitNormal hS y)+height hS y x • unitNormal hS y=x.val
    exact sub_add_cancel _ _
  have hnorm := congrArg (fun z => ‖z‖^2) hdecomp
  simp only [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, add_zero,
    norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs, sq_abs, norm_eq_radius,
    Submodule.norm_coe] at hnorm
  nlinarith [RoundBallGraph.capRoot_nonneg S (projection hS y x)]

theorem capMap_projection (hS : 0 < S) (y x : Sphere d S)
    (hx : 0 ≤ height hS y x) : capMap hS y (projection hS y x) = x := by
  have hproj : ‖projection hS y x‖ ≤ S := by
    simpa only [projection, norm_eq_radius] using
      projectionToHyperplane_norm_le (unitNormal hS y) (norm_unitNormal hS y) x.val
  apply Subtype.ext
  rw [capMap_coe hS y hproj, capRoot_projection_eq_height hS y x hx]
  exact (normalFrame (unitNormal hS y) (norm_unitNormal hS y)).apply_symm_apply x.val

theorem capMap_height_pos (hS : 0 < S) (y : Sphere d S)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ < S) :
    0 < height hS y (capMap hS y v) := by
  rw [height_capMap hS y hv.le]
  have hsq := RoundBallGraph.capRoot_sq hS.le hv.le
  nlinarith [RoundBallGraph.capRoot_nonneg S v,norm_nonneg v]

theorem tent_capMap (hS : 0 < S) (y : Sphere d S) (s : ℝ)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ < S) :
    tent hS y s (capMap hS y v) = max 0 (s-‖v‖) := by
  rw [tent, ite_eq_left (capMap_height_pos hS y hv), projection_capMap hS y hv.le]

theorem tent_pos_iff_mem_capMap_disk (hS : 0 < S) (y : Sphere d S)
    {s : ℝ} (hsS : s < S) (x : Sphere d S) :
    0 < tent hS y s x ↔ x ∈ capMap hS y '' ball 0 s := by
  constructor
  · intro hx
    obtain ⟨hh,hp⟩ := (tent_pos_iff hS y s x).mp hx
    exact ⟨projection hS y x,by simpa only [mem_ball,dist_zero_right] using hp,
      capMap_projection hS y x hh.le⟩
  · rintro ⟨v,hv,rfl⟩
    have hv' : ‖v‖ < s := by simpa only [mem_ball,dist_zero_right] using hv
    rw [tent_capMap hS y s (hv'.trans hsS)]
    exact lt_max_of_lt_right (sub_pos.mpr hv')

theorem capMap_lipschitzOn (hS : 0 < S) (y : Sphere d S) {a : ℝ}
    (ha : a ≤ 7*S/40) : LipschitzOnWith (6/5) (capMap hS y) (closedBall 0 a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  have hv' : ‖v‖ ≤ S := by have := mem_closedBall_zero_iff.mp hv; linarith
  have hw' : ‖w‖ ≤ S := by have := mem_closedBall_zero_iff.mp hw; linarith
  rw [Subtype.dist_eq,capMap_coe hS y hv',capMap_coe hS y hw']
  exact RoundBallGraph.spherePoint_dist_le hS ha
    (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (norm_unitNormal hS y) hv hw

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundSphere.capMap_projection,
      ``ExtendibilityPaper.Geometry.RoundSphere.tent_pos_iff_mem_capMap_disk,
      ``ExtendibilityPaper.Geometry.RoundSphere.capMap_lipschitzOn] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
