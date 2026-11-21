import ExtendibilityPaper.Geometry.MicroRecipe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Metric bounds for microscopic graph recipes

Both graph disks and their enclosed lens lie within distance `3r` of a chosen
common boundary point. Thickening by at most `3r` places the literal BCDE
configuration in the open ball of radius `6r`. The unit boundary point is an
explicit hypothesis; no nonempty equator is inferred in dimension zero.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace GraphFrame

theorem horizontal_norm (f : GraphFrame E F) (x : E) : ‖f.chart (x, 0)‖ = ‖x‖ := by
  have h := f.horizontal_isometry.dist_eq x 0
  change dist (f.chart (x, 0)) (f.chart 0) = dist x 0 at h
  simpa using h

theorem vertical_norm (f : GraphFrame E F) (t : ℝ) : ‖f.chart (0, t)‖ = |t| := by
  have hp : (0, t) = t • ((0, 1) : E × ℝ) := by ext <;> simp
  rw [hp, map_smul, norm_smul, f.vertical_unit, mul_one, Real.norm_eq_abs]

/-- No orthogonality is needed for this sum bound. -/
theorem chart_norm_le (f : GraphFrame E F) (x : E) (t : ℝ) :
    ‖f.chart (x, t)‖ ≤ ‖x‖ + |t| := by
  have hp : (x, t) = (x, 0) + ((0, t) : E × ℝ) := by ext <;> simp
  rw [hp, map_add]
  exact (norm_add_le _ _).trans_eq (by rw [f.horizontal_norm, f.vertical_norm])

theorem vertical_dist (f : GraphFrame E F) (s t : ℝ) :
    dist (f.chart (0, s)) (f.chart (0, t)) = dist s t := by
  rw [dist_eq_norm, ← map_sub]
  have hp : ((0, s) : E × ℝ) - (0, t) = (0, s - t) := by ext <;> simp
  rw [hp]
  rw [f.vertical_norm, Real.dist_eq]

end GraphFrame

namespace GraphLens

theorem physicalMap_dist_le (f : GraphFrame E F) (center : F) (r : ℝ)
    (p q : E × ℝ) :
    dist (physicalMap f center r p) (physicalMap f center r q) ≤
      |r| * (dist p.1 q.1 + |p.2 - q.2|) := by
  have heq : physicalMap f center r p - physicalMap f center r q =
      r • f.chart (p - q) := by
    simp only [physicalMap, map_sub, smul_sub]
    abel
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
  exact (f.chart_norm_le (p.1 - q.1) (p.2 - q.2)).trans_eq
    (by rw [dist_eq_norm])

omit [NormedSpace ℝ E] in
private theorem horizontal_dist_le_two (x x₀ : E) (hx : ‖x‖ ≤ 1)
    (hx₀ : ‖x₀‖ = 1) : dist x x₀ ≤ 2 := by
  rw [dist_eq_norm]
  calc
    ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

omit [NormedSpace ℝ E] in
theorem lower_height_bound (g : GraphLens E) (x x₀ : E)
    (hx : ‖x‖ ≤ 1) (hx₀ : ‖x₀‖ = 1) : |g.lower x - g.lower x₀| ≤ 1 := by
  have h := g.lower_lipschitz.dist_le_mul_of_le (horizontal_dist_le_two x x₀ hx hx₀)
  norm_num [Real.dist_eq] at h
  exact h

omit [NormedSpace ℝ E] in
theorem upper_height_bound (g : GraphLens E) (x x₀ : E)
    (hx : ‖x‖ ≤ 1) (hx₀ : ‖x₀‖ = 1) : |g.upper x - g.lower x₀| ≤ 1 := by
  rw [g.boundary_eq x₀ hx₀]
  have h := g.upper_lipschitz.dist_le_mul_of_le (horizontal_dist_le_two x x₀ hx hx₀)
  norm_num [Real.dist_eq] at h
  exact h

omit [NormedSpace ℝ E] in
theorem interior_height_bound (g : GraphLens E) (p : E × ℝ) (x₀ : E)
    (hp : p ∈ g.interior) (hx₀ : ‖x₀‖ = 1) : |p.2 - g.lower x₀| ≤ 1 := by
  have hl := abs_le.mp (g.lower_height_bound p.1 x₀ hp.1.le hx₀)
  have hu := abs_le.mp (g.upper_height_bound p.1 x₀ hp.1.le hx₀)
  apply abs_le.mpr
  constructor <;> linarith [hp.2.1, hp.2.2]

private theorem physical_dist_le_three_mul (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 ≤ r) (p : E × ℝ) (x₀ : E)
    (hp : ‖p.1‖ ≤ 1) (hx₀ : ‖x₀‖ = 1) (ht : |p.2 - g.lower x₀| ≤ 1) :
    dist (physicalMap f center r p) (physicalMap f center r (x₀, g.lower x₀)) ≤
      3 * r := by
  calc
    _ ≤ |r| * (dist p.1 x₀ + |p.2 - g.lower x₀|) := physicalMap_dist_le ..
    _ ≤ r * (2 + 1) := by
      rw [abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (horizontal_dist_le_two p.1 x₀ hp hx₀) ht) hr
    _ = 3 * r := by ring

/-- The lower physical sheet lies in the common `3r` ball. -/
theorem physicalLower_subset_closedBall (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 ≤ r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    g.physicalLower f center r ⊆
      Metric.closedBall (physicalMap f center r (x₀, g.lower x₀)) (3 * r) := by
  rintro _ ⟨p, hp, rfl⟩
  apply physical_dist_le_three_mul g f center r hr p x₀ hp.1 hx₀
  rw [hp.2]
  exact g.lower_height_bound p.1 x₀ hp.1 hx₀

/-- The upper physical sheet lies in the same `3r` ball. -/
theorem physicalUpper_subset_closedBall (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 ≤ r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    g.physicalUpper f center r ⊆
      Metric.closedBall (physicalMap f center r (x₀, g.lower x₀)) (3 * r) := by
  rintro _ ⟨p, hp, rfl⟩
  apply physical_dist_le_three_mul g f center r hr p x₀ hp.1 hx₀
  rw [hp.2]
  exact g.upper_height_bound p.1 x₀ hp.1 hx₀

/-- Every point of the enclosed lens lies in the same `3r` ball. -/
theorem physicalInterior_subset_closedBall (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 ≤ r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    g.physicalInterior f center r ⊆
      Metric.closedBall (physicalMap f center r (x₀, g.lower x₀)) (3 * r) := by
  rintro _ ⟨p, hp, rfl⟩
  exact physical_dist_le_three_mul g f center r hr p x₀ hp.1.le hx₀
    (g.interior_height_bound p x₀ hp hx₀)

omit [NormedSpace ℝ F] in
private theorem thickening_subset_six_ball (s : Set F) (c₀ : F) (r a : ℝ)
    (hs : s ⊆ Metric.closedBall c₀ (3 * r)) (ha : a ≤ 3 * r) :
    Metric.thickening a s ⊆ Metric.ball c₀ (6 * r) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  have hyc := hs hy
  change dist y c₀ ≤ 3 * r at hyc
  change dist x c₀ < 6 * r
  calc
    dist x c₀ ≤ dist x y + dist y c₀ := dist_triangle _ _ _
    _ < a + 3 * r := add_lt_add_of_lt_of_le hxy hyc
    _ ≤ 6 * r := by linarith

/-- The entire literal BCDE configuration fits in the open `6r` ball.
The hypothesis also covers `a ≤ 0`, when the thickenings are empty. -/
theorem configuration_support_subset_ball (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (hr : 0 < r) (ha : a ≤ 3 * r)
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g.configuration f center r a).support ⊆
      Metric.ball (physicalMap f center r (x₀, g.lower x₀)) (6 * r) := by
  rw [g.configuration_support]
  intro x hx
  rcases hx with (hi | hl) | hu
  · have h := g.physicalInterior_subset_closedBall f center r hr.le x₀ hx₀ hi
    change dist x (physicalMap f center r (x₀, g.lower x₀)) ≤ 3 * r at h
    change dist x (physicalMap f center r (x₀, g.lower x₀)) < 6 * r
    linarith
  · exact thickening_subset_six_ball _ _ r a
      (g.physicalLower_subset_closedBall f center r hr.le x₀ hx₀) ha hl
  · exact thickening_subset_six_ball _ _ r a
      (g.physicalUpper_subset_closedBall f center r hr.le x₀ hx₀) ha hu

/-- The chosen center is an actual common boundary point of both physical sheets. -/
theorem boundary_point_mem_physicalSheets (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    physicalMap f center r (x₀, g.lower x₀) ∈
      g.physicalLower f center r ∩ g.physicalUpper f center r := by
  constructor
  · exact ⟨(x₀, g.lower x₀), ⟨hx₀.le, rfl⟩, rfl⟩
  · exact ⟨(x₀, g.lower x₀), ⟨hx₀.le, g.boundary_eq x₀ hx₀⟩, rfl⟩

/-- The manuscript's `r ≤ R / 6` scale condition yields an actual radius-`R` ball. -/
theorem configuration_support_subset_ball_of_scale_le
    (g : GraphLens E) (f : GraphFrame E F) (center : F) (r a R : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (hscale : r ≤ R / 6)
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g.configuration f center r a).support ⊆
      Metric.ball (physicalMap f center r (x₀, g.lower x₀)) R :=
  (g.configuration_support_subset_ball f center r a hr ha x₀ hx₀).trans
    (Metric.ball_subset_ball (by linarith))

/-- Subtract the horizontal chart after undoing physical scale and translation. -/
def normalizedDeviation (f : GraphFrame E F) (center : F) (r : ℝ)
    (h : E → ℝ) (x : E) : F :=
  r⁻¹ • (physicalMap f center r (x, h x) - center) - f.chart (x, 0)

theorem normalizedDeviation_eq (f : GraphFrame E F) (center : F) (r : ℝ)
    (hr : r ≠ 0) (h : E → ℝ) (x : E) :
    normalizedDeviation f center r h x = f.chart (0, h x) := by
  simp only [normalizedDeviation, physicalMap, add_sub_cancel_left,
    inv_smul_smul₀ hr]
  rw [← map_sub]
  congr 1
  ext <;> simp

/-- The normalized graph deviation has the literal half-Lipschitz constant. -/
theorem normalizedDeviation_lipschitz (f : GraphFrame E F) (center : F) (r : ℝ)
    (hr : r ≠ 0) (h : E → ℝ) (hh : LipschitzWith (1 / 2) h) :
    LipschitzWith (1 / 2) (normalizedDeviation f center r h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [normalizedDeviation_eq f center r hr, normalizedDeviation_eq f center r hr,
    f.vertical_dist]
  exact hh.dist_le_mul x y

theorem normalizedLower_lipschitz (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    LipschitzWith (1 / 2) (normalizedDeviation f center r g.lower) :=
  normalizedDeviation_lipschitz f center r hr g.lower g.lower_lipschitz

theorem normalizedUpper_lipschitz (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    LipschitzWith (1 / 2) (normalizedDeviation f center r g.upper) :=
  normalizedDeviation_lipschitz f center r hr g.upper g.upper_lipschitz

/-- Keeping the translation in the normalized physical sheet changes only a
constant, so the manuscript's literal normalized difference is half-Lipschitz too. -/
theorem normalizedPhysicalSheet_lipschitz (f : GraphFrame E F) (center : F) (r : ℝ)
    (hr : r ≠ 0) (h : E → ℝ) (hh : LipschitzWith (1 / 2) h) :
    LipschitzWith (1 / 2)
      (fun x => r⁻¹ • physicalMap f center r (x, h x) - f.chart (x, 0)) := by
  have heq (x : E) : r⁻¹ • physicalMap f center r (x, h x) - f.chart (x, 0) =
      r⁻¹ • center + f.chart (0, h x) := by
    simp only [physicalMap, smul_add, inv_smul_smul₀ hr]
    have hchart : f.chart (x, h x) - f.chart (x, 0) = f.chart (0, h x) := by
      rw [← map_sub]
      congr 1
      ext <;> simp
    rw [add_sub_assoc, hchart]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [heq, heq, dist_add_left, f.vertical_dist]
  exact hh.dist_le_mul x y

end GraphLens
end ExtendibilityPaper.Geometry.MicroRecipe
