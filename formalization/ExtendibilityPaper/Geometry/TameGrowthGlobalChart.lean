import ExtendibilityPaper.Geometry.MicroRecipeExtension
import ExtendibilityPaper.Geometry.MicroRecipePerturbation
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.SmallPerturbation
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A global ambient homeomorphism extending a local normal chart

Project normal coordinates nonexpansively to a closed ball times a closed
height interval, and extend the local chart's displacement by composition.
A displacement Lipschitz constant below one is preserved by this explicit
extension. The small-perturbation theorem produces a global homeomorphism
which agrees exactly with the original chart throughout the parameter box.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Translate and rescale the nonexpansive projection onto the unit ball. -/
def closedBallProjection (center : V) (radius : ℝ) (x : V) : V :=
  center + radius • MicroRecipe.unitBallProjection (radius⁻¹ • (x - center))

theorem closedBallProjection_mem (center : V) {radius : ℝ} (hradius : 0 < radius) (x : V) :
    closedBallProjection center radius x ∈ Metric.closedBall center radius := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [closedBallProjection, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hradius]
  exact (mul_le_mul_of_nonneg_left (MicroRecipe.unitBallProjection_norm_le _) hradius.le).trans_eq
    (mul_one radius)

theorem closedBallProjection_eq_self (center : V) {radius : ℝ} (hradius : 0 < radius)
    {x : V} (hx : x ∈ Metric.closedBall center radius) :
    closedBallProjection center radius x = x := by
  have hscaled : ‖radius⁻¹ • (x - center)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradius)]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    calc
      radius⁻¹ * ‖x - center‖ ≤ radius⁻¹ * radius :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hradius.le)
      _ = 1 := inv_mul_cancel₀ hradius.ne'
  rw [closedBallProjection, MicroRecipe.unitBallProjection_eq_self _ hscaled,
    smul_smul, mul_inv_cancel₀ hradius.ne', one_smul]
  abel

theorem closedBallProjection_lipschitz (center : V) {radius : ℝ} (hradius : 0 < radius) :
    LipschitzWith 1 (closedBallProjection center radius) := by
  apply LipschitzWith.mk_one
  intro x y
  calc
    dist (closedBallProjection center radius x) (closedBallProjection center radius y) =
        radius * dist (MicroRecipe.unitBallProjection (radius⁻¹ • (x-center)))
          (MicroRecipe.unitBallProjection (radius⁻¹ • (y-center))) := by
      simp only [closedBallProjection, dist_add_left, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos hradius]
    _ ≤ radius * dist (radius⁻¹ • (x-center)) (radius⁻¹ • (y-center)) :=
      mul_le_mul_of_nonneg_left (MicroRecipe.unitBallProjection_dist_le _ _) hradius.le
    _ = dist x y := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradius),
        dist_sub_right, ← mul_assoc, mul_inv_cancel₀ hradius.ne', one_mul]

/-- The parameter box projection uses the product maximum metric. -/
def normalBoxProjection (center : V) (radius depth : ℝ) (hdepth : 0 ≤ depth)
    (z : V × ℝ) : V × ℝ :=
  (closedBallProjection center radius z.1, (Set.projIcc (-depth) depth (by linarith) z.2 : ℝ))

theorem normalBoxProjection_mem (center : V) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth) (z : V × ℝ) :
    normalBoxProjection center radius depth hdepth z ∈
      Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth :=
  ⟨closedBallProjection_mem center hradius z.1, (Set.projIcc (-depth) depth (by linarith) z.2).property⟩

theorem normalBoxProjection_eq_self (center : V) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth) {z : V × ℝ}
    (hz : z ∈ Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth) :
    normalBoxProjection center radius depth hdepth z = z := by
  apply Prod.ext
  · exact closedBallProjection_eq_self center hradius hz.1
  · exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) hz.2)

theorem normalBoxProjection_lipschitz (center : V) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth) :
    LipschitzWith 1 (normalBoxProjection center radius depth hdepth) := by
  apply LipschitzWith.mk_one
  intro p q
  rw [Prod.dist_eq]
  apply max_le
  · have h := (closedBallProjection_lipschitz center hradius).dist_le_mul p.1 q.1
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (le_max_left _ _)
  · have h := (LipschitzWith.projIcc (a := -depth) (b := depth) (by linarith)).dist_le_mul p.2 q.2
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (le_max_right _ _)

end Projection

section GlobalChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend the chart displacement by explicit nonexpansive projection in
normal coordinates. -/
def extendedNormalDisplacement (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) (radius depth : ℝ) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) (x : E) : E :=
  let z := normalBoxProjection center radius depth hdepth ((normalFrame n₀ hn₀).symm x)
  G z - normalFrame n₀ hn₀ z

/-- The candidate global ambient chart is the identity plus the extended displacement. -/
def globalNormalChartMap (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) (radius depth : ℝ) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) (x : E) : E :=
  x + extendedNormalDisplacement n₀ hn₀ center radius depth hdepth G x

theorem extendedNormalDisplacement_lipschitz (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0}
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    LipschitzWith c (extendedNormalDisplacement n₀ hn₀ center radius depth hdepth G) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let px := normalBoxProjection center radius depth hdepth ((normalFrame n₀ hn₀).symm x)
  let py := normalBoxProjection center radius depth hdepth ((normalFrame n₀ hn₀).symm y)
  have hpx := normalBoxProjection_mem center hradius hdepth ((normalFrame n₀ hn₀).symm x)
  have hpy := normalBoxProjection_mem center hradius hdepth ((normalFrame n₀ hn₀).symm y)
  have hp : dist px py ≤ dist x y := by
    exact ((normalBoxProjection_lipschitz center hradius hdepth).dist_le_mul _ _).trans
      (by simpa only [NNReal.coe_one, one_mul] using normalFrame_symm_dist_le n₀ hn₀ x y)
  exact (hG.dist_le_mul px hpx py hpy).trans (mul_le_mul_of_nonneg_left hp c.coe_nonneg)

theorem globalNormalChartMap_displacement_lipschitz (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0}
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    LipschitzWith c (fun x => globalNormalChartMap n₀ hn₀ center radius depth hdepth G x - x) := by
  simpa only [globalNormalChartMap, add_sub_cancel_left] using
    extendedNormalDisplacement_lipschitz n₀ hn₀ center hradius hdepth G hG

/-- The extension agrees literally with the original chart on the entire box. -/
theorem globalNormalChartMap_eq (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth) (G : normalHyperplane n₀ × ℝ → E)
    {z : normalHyperplane n₀ × ℝ}
    (hz : z ∈ Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth) :
    globalNormalChartMap n₀ hn₀ center radius depth hdepth G (normalFrame n₀ hn₀ z) = G z := by
  simp only [globalNormalChartMap, extendedNormalDisplacement,
    ContinuousLinearEquiv.symm_apply_apply, normalBoxProjection_eq_self center hradius hdepth hz]
  abel

theorem globalNormalChartMap_lipschitz (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0}
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    LipschitzWith (1 + c) (globalNormalChartMap n₀ hn₀ center radius depth hdepth G) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (extendedNormalDisplacement_lipschitz n₀ hn₀ center hradius hdepth G hG).dist_le_mul x y
  have htri := dist_add_add_le x
    (extendedNormalDisplacement n₀ hn₀ center radius depth hdepth G x) y
    (extendedNormalDisplacement n₀ hn₀ center radius depth hdepth G y)
  simp only [NNReal.coe_add, NNReal.coe_one]
  change dist (x + _) (y + _) ≤ (1 + (c : ℝ)) * dist x y
  nlinarith

theorem globalNormalChartMap_inverse_dist_bound (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) (x y : E) :
    dist x y ≤ (1 - (c : ℝ))⁻¹ *
      dist (globalNormalChartMap n₀ hn₀ center radius depth hdepth G x)
        (globalNormalChartMap n₀ hn₀ center radius depth hdepth G y) :=
  perturbation_inverse_bound _ hc
    (globalNormalChartMap_displacement_lipschitz n₀ hn₀ center hradius hdepth G hG) x y

variable [CompleteSpace E]

theorem globalNormalChartMap_bijective (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    Function.Bijective (globalNormalChartMap n₀ hn₀ center radius depth hdepth G) :=
  perturbation_bijective _ hc
    (globalNormalChartMap_displacement_lipschitz n₀ hn₀ center hradius hdepth G hG)

/-- The global ambient homeomorphism obtained from the explicit projection extension. -/
def globalNormalChartHomeomorph (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) : E ≃ₜ E :=
  MicroRecipe.smallDisplacementHomeomorph
    (extendedNormalDisplacement n₀ hn₀ center radius depth hdepth G) hc
    (extendedNormalDisplacement_lipschitz n₀ hn₀ center hradius hdepth G hG)

@[simp]
theorem globalNormalChartHomeomorph_apply (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) (x : E) :
    globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG x =
      globalNormalChartMap n₀ hn₀ center radius depth hdepth G x := rfl

theorem globalNormalChartHomeomorph_eq (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth))
    {z : normalHyperplane n₀ × ℝ}
    (hz : z ∈ Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth) :
    globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG
      (normalFrame n₀ hn₀ z) = G z :=
  globalNormalChartMap_eq n₀ hn₀ center hradius hdepth G hz

theorem globalNormalChartHomeomorph_lipschitz (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    LipschitzWith (1 + c) (globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG) :=
  MicroRecipe.smallDisplacementHomeomorph_lipschitz _ hc _

theorem globalNormalChartHomeomorph_symm_lipschitz (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth)) :
    LipschitzWith (1 - c)⁻¹
      (globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG).symm :=
  MicroRecipe.smallDisplacementHomeomorph_symm_lipschitz _ hc _

/-- The global inverse recovers the exact original normal coordinates. -/
theorem globalNormalChartHomeomorph_symm_apply_chart (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth))
    {z : normalHyperplane n₀ × ℝ}
    (hz : z ∈ Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth) :
    (globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG).symm (G z) =
      normalFrame n₀ hn₀ z := by
  rw [← globalNormalChartHomeomorph_eq n₀ hn₀ center hradius hdepth G hc hG hz]
  exact Homeomorph.symm_apply_apply _ _

/-- Every set inside the parameter box has precisely its original chart
image under the global ambient homeomorphism. -/
theorem globalNormalChartHomeomorph_image (n₀ : E) (hn₀ : ‖n₀‖ = 1)
    (center : normalHyperplane n₀) {radius depth : ℝ}
    (hradius : 0 < radius) (hdepth : 0 ≤ depth)
    (G : normalHyperplane n₀ × ℝ → E) {c : ℝ≥0} (hc : c < 1)
    (hG : LipschitzOnWith c (fun z => G z - normalFrame n₀ hn₀ z)
      (Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth))
    {S : Set (normalHyperplane n₀ × ℝ)}
    (hS : S ⊆ Metric.closedBall center radius ×ˢ Set.Icc (-depth) depth) :
    globalNormalChartHomeomorph n₀ hn₀ center hradius hdepth G hc hG ''
      (normalFrame n₀ hn₀ '' S) = G '' S := by
  rw [← Set.image_comp]
  apply Set.image_congr
  intro z hz
  exact globalNormalChartHomeomorph_eq n₀ hn₀ center hradius hdepth G hc hG (hS hz)

end GlobalChart
end ExtendibilityPaper.Geometry
