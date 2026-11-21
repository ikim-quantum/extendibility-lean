import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Canonical Lipschitz extension from the closed unit disk

Radial projection onto the closed unit ball of a real inner product space
is nonexpansive. Composing a disk-controlled function with this projection
preserves its precise Lipschitz constant. Functions agreeing on the sphere
have extensions agreeing outside the open ball, as used in the manuscript's
global graph coordinates for microscopic recipes.
-/
noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The identity inside the closed unit disk and radial projection outside. -/
def unitBallProjection (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem unitBallProjection_eq_self {x : E} (hx : ‖x‖ ≤ 1) :
    unitBallProjection x = x := by
  simp only [unitBallProjection,max_eq_left hx,inv_one,one_smul]

theorem unitBallProjection_eq_normalized {x : E} (hx : 1 ≤ ‖x‖) :
    unitBallProjection x = ‖x‖⁻¹ • x := by
  rw [unitBallProjection,max_eq_right hx]

theorem norm_unitBallProjection_le (x : E) : ‖unitBallProjection x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rwa [unitBallProjection_eq_self hx]
  · rw [unitBallProjection_eq_normalized (le_of_not_ge hx),norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_of_not_ge hx))),
      inv_mul_cancel₀ (by linarith [norm_nonneg x])]

theorem norm_unitBallProjection_eq_one {x : E} (hx : 1 ≤ ‖x‖) :
    ‖unitBallProjection x‖ = 1 := by
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rw [unitBallProjection_eq_normalized hx,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

/-- The literal radial formula satisfies the metric projection inequality. -/
theorem unitBallProjection_variational (x z : E) (hz : ‖z‖ ≤ 1) :
    inner ℝ (x-unitBallProjection x) (z-unitBallProjection x) ≤ 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [unitBallProjection_eq_self hx,sub_self,inner_zero_left]
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hx0 : 0 < ‖x‖ := by linarith
    have hp : ‖unitBallProjection x‖ = 1 := norm_unitBallProjection_eq_one hx1
    have hres : x-unitBallProjection x = (‖x‖-1) • unitBallProjection x := by
      rw [unitBallProjection_eq_normalized hx1,smul_smul]
      rw [sub_mul,mul_inv_cancel₀ hx0.ne',one_mul,sub_smul,one_smul]
    rw [hres,real_inner_smul_left]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hp,one_pow]
    have hi := real_inner_le_norm (unitBallProjection x) z
    rw [hp,one_mul] at hi
    linarith

/-- The projection does not increase distance; the constant is exactly one. -/
theorem unitBallProjection_dist_le (x y : E) :
    dist (unitBallProjection x) (unitBallProjection y) ≤ dist x y := by
  let p := unitBallProjection x
  let q := unitBallProjection y
  have hx := unitBallProjection_variational x q (norm_unitBallProjection_le y)
  have hy := unitBallProjection_variational y p (norm_unitBallProjection_le x)
  have hxy : ‖p-q‖^2 ≤ inner ℝ (p-q) (x-y) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [p,q] at hx hy ⊢
    simp only [inner_sub_left,inner_sub_right] at hx hy ⊢
    simp only [real_inner_comm (unitBallProjection x) x,
      real_inner_comm (unitBallProjection y) x,
      real_inner_comm (unitBallProjection x) y,
      real_inner_comm (unitBallProjection y) y] at hx hy
    linarith
  have hi := real_inner_le_norm (p-q) (x-y)
  rw [dist_eq_norm,dist_eq_norm]
  change ‖p-q‖ ≤ ‖x-y‖
  nlinarith [norm_nonneg (p-q),norm_nonneg (x-y)]

theorem lipschitz_unitBallProjection : LipschitzWith 1 (unitBallProjection (E:=E)) :=
  LipschitzWith.mk_one unitBallProjection_dist_le

theorem unitBallProjection_mem (x : E) : unitBallProjection x ∈ closedBall (0:E) 1 :=
  mem_closedBall_zero_iff.mpr (norm_unitBallProjection_le x)

section Extension
variable {F : Type*} [PseudoMetricSpace F]

/-- A particular global extension using only values in the closed disk. -/
def unitDiskExtension (f : E → F) (x : E) : F := f (unitBallProjection x)

omit [PseudoMetricSpace F] in
theorem unitDiskExtension_agrees (f : E → F) :
    EqOn (unitDiskExtension f) f (closedBall (0:E) 1) := by
  intro x hx
  rw [unitDiskExtension,unitBallProjection_eq_self (mem_closedBall_zero_iff.mp hx)]

theorem unitDiskExtension_lipschitz {f : E → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (closedBall (0:E) 1)) :
    LipschitzWith K (unitDiskExtension f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hf.dist_le_mul _ (unitBallProjection_mem x) _ (unitBallProjection_mem y)).trans
    (mul_le_mul_of_nonneg_left (unitBallProjection_dist_le x y) K.coe_nonneg)

omit [PseudoMetricSpace F] in
/-- Matching boundary values give matching global extensions on the full
complement of the open unit disk, including its boundary. -/
theorem unitDiskExtension_eq_outside {f g : E → F}
    (hfg : EqOn f g (sphere (0:E) 1)) {x : E} (hx : 1 ≤ ‖x‖) :
    unitDiskExtension f x = unitDiskExtension g x :=
  hfg (mem_sphere_zero_iff_norm.mpr (norm_unitBallProjection_eq_one hx))

end Extension
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.unitBallProjection_variational,
      ``ExtendibilityPaper.Geometry.unitBallProjection_dist_le,
      ``ExtendibilityPaper.Geometry.lipschitz_unitBallProjection,
      ``ExtendibilityPaper.Geometry.unitDiskExtension_agrees,
      ``ExtendibilityPaper.Geometry.unitDiskExtension_lipschitz,
      ``ExtendibilityPaper.Geometry.unitDiskExtension_eq_outside] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
