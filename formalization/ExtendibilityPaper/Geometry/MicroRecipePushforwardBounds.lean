import ExtendibilityPaper.Geometry.MicroRecipePushforward
import ExtendibilityPaper.Geometry.MicroRecipeBounds

/-!
# Quantitative support bounds in nonlinear physical coordinates

The closed source lens lies in a radius-two ball around any unit-base boundary
point in the maximum product metric. A Lipschitz physical coordinate map
therefore puts the entire recipe, including radius-`a` neighborhoods, inside
an actual ball of radius `2K+a`. A separate theorem accepts a quantitative
bound on the closed lens image when sharper geometric estimates are available.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem closedLens_dist_to_boundary_le_two (g : GraphLens E)
    (p : E × ℝ) (hp : p ∈ g.closedLens) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    dist p (x₀, g.lower x₀) ≤ 2 := by
  have hhoriz : dist p.1 x₀ ≤ 2 := by
    rw [dist_eq_norm]
    have h := norm_sub_le p.1 x₀
    linarith [hp.1]
  have hlo := abs_le.mp (g.lower_height_bound p.1 x₀ hp.1 hx₀)
  have hup := abs_le.mp (g.upper_height_bound p.1 x₀ hp.1 hx₀)
  have hheight : |p.2 - g.lower x₀| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hp.2.1, hp.2.2]
  rw [Prod.dist_eq]
  apply max_le hhoriz
  rw [Real.dist_eq]
  linarith

/-- A metric bound on the physical closed lens implies the same bound on
each literal sheet and every enclosed point. -/
theorem image_closedLens_subset_closedBall_of_lipschitz (g : GraphLens E)
    (Φ : E × ℝ → F) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    Φ '' g.closedLens ⊆ Metric.closedBall (Φ (x₀, g.lower x₀)) (2 * (K : ℝ)) := by
  rintro _ ⟨p, hp, rfl⟩
  change dist (Φ p) (Φ (x₀, g.lower x₀)) ≤ 2 * (K : ℝ)
  calc
    _ ≤ (K : ℝ) * dist p (x₀, g.lower x₀) := hΦ.dist_le_mul _ _
    _ ≤ (K : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (g.closedLens_dist_to_boundary_le_two p hp x₀ hx₀) K.coe_nonneg
    _ = _ := mul_comm _ _

private theorem thickening_subset_ball_of_subset_closedBall
    {S : Set F} {c : F} {D a : ℝ} (hS : S ⊆ Metric.closedBall c D) :
    Metric.thickening a S ⊆ Metric.ball c (D + a) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  have hyc : dist y c ≤ D := hS hy
  change dist x c < D + a
  have h := dist_triangle x y c
  linarith

/-- A proved radius bound on the image of the closed lens yields the full
physical support bound after adding the actual neighborhood radius. -/
theorem configurationOfMap_support_subset_ball_of_closedLens_bound (g : GraphLens E)
    (Φ : E × ℝ → F) {c : F} {D a : ℝ} (ha : 0 < a)
    (hbound : Φ '' g.closedLens ⊆ Metric.closedBall c D) :
    (g.configurationOfMap Φ a).support ⊆ Metric.ball c (D + a) := by
  rw [configurationOfMap_support]
  intro x hx
  rcases hx with (hi | hl) | hu
  · have hxc : dist x c ≤ D :=
      hbound ((Set.image_mono g.interior_subset_closedLens) hi)
    change dist x c < D + a
    linarith
  · exact thickening_subset_ball_of_subset_closedBall
      ((Set.image_mono g.lowerSheet_subset_closedLens).trans hbound) hl
  · exact thickening_subset_ball_of_subset_closedBall
      ((Set.image_mono g.upperSheet_subset_closedLens).trans hbound) hu

/-- The entire actual recipe has a quantitative support bound derived from
the physical chart's Lipschitz constant. -/
theorem configurationOfMap_support_subset_ball_of_lipschitz (g : GraphLens E)
    (Φ : E × ℝ → F) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {a : ℝ} (ha : 0 < a) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g.configurationOfMap Φ a).support ⊆
      Metric.ball (Φ (x₀, g.lower x₀)) (2 * (K : ℝ) + a) :=
  g.configurationOfMap_support_subset_ball_of_closedLens_bound Φ ha
    (g.image_closedLens_subset_closedBall_of_lipschitz Φ hΦ x₀ hx₀)

theorem pushforwardConfiguration_support_subset_ball (g : GraphLens E)
    (e : (E × ℝ) ≃ₜ F) {K : ℝ≥0} (he : LipschitzWith K e)
    {a : ℝ} (ha : 0 < a) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g.pushforwardConfiguration e a).support ⊆
      Metric.ball (e (x₀, g.lower x₀)) (2 * (K : ℝ) + a) :=
  g.configurationOfMap_support_subset_ball_of_lipschitz e he ha x₀ hx₀

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
