import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Direct small-cap estimates for a round sphere

These bounds follow from the square-root graph formula on a tangent disk
of radius at most `7/40` of the sphere radius. They do not rely on a
large-scale collar or on an assumed Lipschitz estimate for the chart.
-/

noncomputable section
open scoped NNReal InnerProductSpace

namespace ExtendibilityPaper.Geometry.RoundBallGraph

variable {E : Type*} [NormedAddCommGroup E]

def capRoot (S : ℝ) (x : E) : ℝ := Real.sqrt (S ^ 2 - ‖x‖ ^ 2)

def height (S : ℝ) (x : E) : ℝ := capRoot S x - S

theorem capRoot_nonneg (S : ℝ) (x : E) : 0 ≤ capRoot S x := Real.sqrt_nonneg _

theorem capRoot_sq {S : ℝ} (hS : 0 ≤ S) {x : E} (hx : ‖x‖ ≤ S) :
    capRoot S x ^ 2 = S ^ 2 - ‖x‖ ^ 2 := by
  apply Real.sq_sqrt
  have hsq := mul_le_mul hx hx (norm_nonneg x) hS
  nlinarith

theorem capRoot_le {S : ℝ} (hS : 0 ≤ S) {x : E} (hx : ‖x‖ ≤ S) :
    capRoot S x ≤ S := by
  have hs := capRoot_sq hS hx
  nlinarith [capRoot_nonneg S x, sq_nonneg ‖x‖]

/-- On the small tangent disk the remaining radial coordinate is
uniformly bounded away from zero. -/
theorem capRoot_lower {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    7 * S / 8 ≤ capRoot S x := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxs : ‖x‖ ≤ 7 * S / 40 := hx'.trans ha
  have hsq := mul_le_mul hxs hxs (norm_nonneg x) (by linarith : 0 ≤ 7 * S / 40)
  have hs := capRoot_sq hS.le (show ‖x‖ ≤ S by linarith)
  nlinarith [capRoot_nonneg S x]

theorem capRoot_lower_five_sixths {S a : ℝ} (hS : 0 < S) (ha : a ≤ S / 6)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    5 * S / 6 ≤ capRoot S x := by
  have := capRoot_lower hS (show a ≤ 7 * S / 40 by linarith) hx
  linarith

/-- A stronger radial estimate controls normal tilt directly. -/
theorem capRoot_lower_thirtyNineFortieths {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    39 * S / 40 ≤ capRoot S x := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxs : ‖x‖ ≤ 7 * S / 40 := hx'.trans ha
  have hsq := mul_le_mul hxs hxs (norm_nonneg x) (by linarith : 0 ≤ 7 * S / 40)
  have hs := capRoot_sq hS.le (show ‖x‖ ≤ S by linarith)
  nlinarith [capRoot_nonneg S x]

@[simp] theorem height_zero {S : ℝ} (hS : 0 ≤ S) : height S (0 : E) = 0 := by
  simp [height, capRoot, Real.sqrt_sq hS]

theorem height_nonpos {S : ℝ} (hS : 0 ≤ S) {x : E} (hx : ‖x‖ ≤ S) :
    height S x ≤ 0 := sub_nonpos.mpr (capRoot_le hS hx)

/-- The graph's vertical displacement is quadratic in the tangent coordinate. -/
theorem abs_height_le_norm_sq_div {S : ℝ} (hS : 0 < S) {x : E} (hx : ‖x‖ ≤ S) :
    |height S x| ≤ ‖x‖ ^ 2 / S := by
  rw [abs_of_nonpos (height_nonpos hS.le hx), le_div_iff₀ hS]
  have hs := capRoot_sq hS.le hx
  have hl := capRoot_le hS.le hx
  have hp := mul_nonneg (sub_nonneg.mpr hl) (capRoot_nonneg S x)
  dsimp [height]
  nlinarith

theorem abs_height_le_radius_fortieth {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) : |height S x| ≤ S / 40 := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [abs_of_nonpos (height_nonpos hS.le (show ‖x‖ ≤ S by linarith))]
  have := capRoot_lower_thirtyNineFortieths hS ha hx
  dsimp [height]
  linarith

theorem abs_height_le_radius_div {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) : |height S x| ≤ S / 36 := by
  have := abs_height_le_radius_fortieth hS ha hx
  linarith

/-- Difference of squares gives the sharp enough small-cap slope estimate,
without differentiating the square root. -/
theorem capRoot_dist_le {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) a)
    (hy : y ∈ Metric.closedBall (0 : E) a) :
    dist (capRoot S x) (capRoot S y) ≤ (1 / 5 : ℝ) * dist x y := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hxS : ‖x‖ ≤ S := by linarith
  have hyS : ‖y‖ ≤ S := by linarith
  have hxs := capRoot_sq hS.le hxS
  have hys := capRoot_sq hS.le hyS
  have hxl := capRoot_lower hS ha hx
  have hyl := capRoot_lower hS ha hy
  have hsum : 0 ≤ capRoot S x + capRoot S y :=
    add_nonneg (capRoot_nonneg S x) (capRoot_nonneg S y)
  have hprod : |capRoot S x - capRoot S y| * (capRoot S x + capRoot S y) =
      |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
    calc
      _ = |(capRoot S x - capRoot S y) * (capRoot S x + capRoot S y)| := by
        rw [abs_mul, abs_of_nonneg hsum]
      _ = |-( (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖))| := by congr 1; nlinarith
      _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  have hdiff : |‖x‖ - ‖y‖| ≤ dist x y := by
    simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y
  have hright : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ dist x y * (7 * S / 20) :=
    mul_le_mul hdiff (by linarith) (add_nonneg (norm_nonneg x) (norm_nonneg y)) (dist_nonneg)
  have hleft : |capRoot S x - capRoot S y| * (7 * S / 4) ≤
      |capRoot S x - capRoot S y| * (capRoot S x + capRoot S y) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [Real.dist_eq]
  apply (mul_le_mul_iff_left₀ hS).mp
  rw [hprod] at hleft
  nlinarith

theorem capRoot_lipschitzOn {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40) :
    LipschitzOnWith (1 / 5) (capRoot (E := E) S) (Metric.closedBall (0 : E) a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa using capRoot_dist_le hS ha hx hy

theorem height_lipschitzOn {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40) :
    LipschitzOnWith (1 / 5) (height (E := E) S) (Metric.closedBall (0 : E) a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [height, dist_sub_right] using (capRoot_lipschitzOn hS ha).dist_le_mul x hx y hy

variable [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The actual sphere graph above an isometric tangent plane. -/
def spherePoint (S : ℝ) (horizontal : E →ₗᵢ[ℝ] F) (n : F) (x : E) : F :=
  horizontal x + capRoot S x • n

/-- The normalized position is the outward unit normal to this round sphere. -/
def normalizedNormal (S : ℝ) (horizontal : E →ₗᵢ[ℝ] F) (n : F) (x : E) : F :=
  S⁻¹ • spherePoint S horizontal n x

theorem spherePoint_norm {S : ℝ} (hS : 0 ≤ S) (horizontal : E →ₗᵢ[ℝ] F)
    {n : F} (hn : ‖n‖ = 1) (horth : ∀ x, inner ℝ (horizontal x) n = 0)
    {x : E} (hx : ‖x‖ ≤ S) : ‖spherePoint S horizontal n x‖ = S := by
  have hs : ‖spherePoint S horizontal n x‖ ^ 2 = S ^ 2 := by
    simp only [spherePoint, norm_add_sq_real, horizontal.norm_map, real_inner_smul_right,
      horth x, mul_zero, add_zero, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      capRoot_sq hS hx]
    ring
  nlinarith [norm_nonneg (spherePoint S horizontal n x)]

@[simp] theorem spherePoint_zero {S : ℝ} (hS : 0 ≤ S)
    (horizontal : E →ₗᵢ[ℝ] F) (n : F) : spherePoint S horizontal n (0 : E) = S • n := by
  simp [spherePoint, capRoot, Real.sqrt_sq hS]

theorem spherePoint_dist_le {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1)
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) a)
    (hy : y ∈ Metric.closedBall (0 : E) a) :
    dist (spherePoint S horizontal n x) (spherePoint S horizontal n y) ≤
      (6 / 5 : ℝ) * dist x y := by
  have hs : dist (capRoot S x • n) (capRoot S y • n) = dist (capRoot S x) (capRoot S y) := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.dist_eq]
  calc
    _ ≤ dist (horizontal x) (horizontal y) + dist (capRoot S x • n) (capRoot S y • n) :=
      dist_add_add_le _ _ _ _
    _ ≤ dist x y + (1 / 5 : ℝ) * dist x y := by
      rw [horizontal.isometry.dist_eq, hs]
      exact add_le_add le_rfl (capRoot_dist_le hS ha hx hy)
    _ = _ := by ring

theorem spherePoint_lipschitzOn {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1) :
    LipschitzOnWith (6 / 5) (spherePoint S horizontal n) (Metric.closedBall (0 : E) a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa using spherePoint_dist_le hS ha horizontal hn hx hy

theorem spherePoint_dist_pole_le {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    dist (spherePoint S horizontal n x) (S • n) ≤ (6 / 5 : ℝ) * ‖x‖ := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hzero : (0 : E) ∈ Metric.closedBall (0 : E) a :=
    Metric.mem_closedBall.mpr (by simpa using (norm_nonneg x).trans hx')
  simpa only [spherePoint_zero hS.le, dist_zero_right] using
    spherePoint_dist_le hS ha horizontal hn hx hzero

theorem normalizedNormal_norm {S : ℝ} (hS : 0 < S) (horizontal : E →ₗᵢ[ℝ] F)
    {n : F} (hn : ‖n‖ = 1) (horth : ∀ x, inner ℝ (horizontal x) n = 0)
    {x : E} (hx : ‖x‖ ≤ S) : ‖normalizedNormal S horizontal n x‖ = 1 := by
  rw [normalizedNormal, norm_smul, spherePoint_norm hS.le horizontal hn horth hx,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS), inv_mul_cancel₀ hS.ne']

@[simp] theorem normalizedNormal_zero {S : ℝ} (hS : 0 < S)
    (horizontal : E →ₗᵢ[ℝ] F) (n : F) : normalizedNormal S horizontal n (0 : E) = n := by
  rw [normalizedNormal, spherePoint_zero hS.le, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

theorem normalizedNormal_dist_le {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1)
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) a)
    (hy : y ∈ Metric.closedBall (0 : E) a) :
    dist (normalizedNormal S horizontal n x) (normalizedNormal S horizontal n y) ≤
      (6 / (5 * S)) * dist x y := by
  rw [normalizedNormal, normalizedNormal, dist_smul₀, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hS)]
  calc
    _ ≤ S⁻¹ * ((6 / 5 : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (spherePoint_dist_le hS ha horizontal hn hx hy)
        (inv_nonneg.mpr hS.le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem normalizedNormal_lipschitzOn {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1) :
    LipschitzOnWith (Real.toNNReal (6 / (5 * S)))
      (normalizedNormal S horizontal n) (Metric.closedBall (0 : E) a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity)]
  exact normalizedNormal_dist_le hS ha horizontal hn hx hy

theorem normalizedNormal_tilt_le {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    ‖normalizedNormal S horizontal n x - n‖ ≤ (6 / (5 * S)) * ‖x‖ := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hzero : (0 : E) ∈ Metric.closedBall (0 : E) a :=
    Metric.mem_closedBall.mpr (by simpa using (norm_nonneg x).trans hx')
  simpa only [normalizedNormal_zero hS, dist_zero_right, dist_eq_norm, sub_zero] using
    normalizedNormal_dist_le hS ha horizontal hn hx hzero

theorem normalizedNormal_tilt_le_one_fifth {S a : ℝ} (hS : 0 < S) (ha : a ≤ 7 * S / 40)
    (horizontal : E →ₗᵢ[ℝ] F) {n : F} (hn : ‖n‖ = 1)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) a) :
    ‖normalizedNormal S horizontal n x - n‖ ≤ (1 / 5 : ℝ) := by
  have hx' : ‖x‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have heq : normalizedNormal S horizontal n x - n =
      S⁻¹ • (horizontal x + height S x • n) := by
    simp only [normalizedNormal, spherePoint, height, smul_add, sub_smul, smul_sub,
      smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS)]
  calc
    _ ≤ S⁻¹ * (‖x‖ + |height S x|) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hS.le)
      simpa only [horizontal.norm_map, norm_smul, hn, mul_one, Real.norm_eq_abs] using
        norm_add_le (horizontal x) (height S x • n)
    _ ≤ S⁻¹ * (7 * S / 40 + S / 40) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hx'.trans ha) (abs_height_le_radius_fortieth hS ha hx))
        (inv_nonneg.mpr hS.le)
    _ = _ := by field_simp; norm_num

end ExtendibilityPaper.Geometry.RoundBallGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBallGraph.capRoot_lower,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.capRoot_lower_thirtyNineFortieths,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.height_zero,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.height_nonpos,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_norm_sq_div,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_radius_div,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_radius_fortieth,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.height_lipschitzOn,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_norm,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_lipschitzOn,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_dist_pole_le,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_norm,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_lipschitzOn,
      ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_tilt_le_one_fifth] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
