import ExtendibilityPaper.Geometry.MicroRecipeEmbedding
import ExtendibilityPaper.Geometry.MicroRecipeBounds
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame

/-!
# Normal-coordinate graph frames and disk normalization

Orthogonal normal coordinates give actual microscopic graph frames whose
inverse contracts distance. Physical dilation therefore has inverse Lipschitz
constant `1/r`. Rescaling a graph over any positive-radius disk preserves its
Lipschitz constant and transports its boundary and interior inequalities to
the unit disk.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

section NormalFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The graph frame supplied by a unit ambient normal vector. -/
def GraphFrame.normal (n : F) (hn : ‖n‖ = 1) : GraphFrame (normalHyperplane n) F where
  chart := normalFrame n hn
  horizontal_isometry := normalFrame_horizontal_isometry n hn
  vertical_unit := normalFrame_vertical_unit n hn

/-- Normal-coordinate inversion is contractive in the maximum product norm. -/
theorem GraphFrame.normal_symm_lipschitz (n : F) (hn : ‖n‖ = 1) :
    LipschitzWith 1 (GraphFrame.normal n hn).chart.symm := by
  apply LipschitzWith.mk_one
  exact normalFrame_symm_dist_le n hn

/-- The physical inverse contracts distances by the reciprocal physical scale. -/
theorem GraphLens.normal_physicalHomeomorph_symm_dist_le
    (n : F) (hn : ‖n‖ = 1) (center : F) (r : ℝ) (hr : 0 < r) (x y : F) :
    dist ((GraphLens.physicalHomeomorph (GraphFrame.normal n hn) center r hr.ne').symm x)
      ((GraphLens.physicalHomeomorph (GraphFrame.normal n hn) center r hr.ne').symm y) ≤
        r⁻¹ * dist x y := by
  change dist ((normalFrame n hn).symm (r⁻¹ • (x - center)))
      ((normalFrame n hn).symm (r⁻¹ • (y - center))) ≤ _
  calc
    _ ≤ dist (r⁻¹ • (x - center)) (r⁻¹ • (y - center)) :=
      normalFrame_symm_dist_le n hn _ _
    _ = r⁻¹ * dist x y := by
      rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

/-- The reciprocal scale packaged as the Lipschitz constant of the actual inverse. -/
theorem GraphLens.normal_physicalHomeomorph_symm_lipschitz
    (n : F) (hn : ‖n‖ = 1) (center : F) (r : ℝ) (hr : 0 < r) :
    LipschitzWith (Real.toNNReal r)⁻¹
      (GraphLens.physicalHomeomorph (GraphFrame.normal n hn) center r hr.ne').symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_inv, Real.coe_toNNReal r hr.le] using
    GraphLens.normal_physicalHomeomorph_symm_dist_le n hn center r hr x y

end NormalFrame

namespace GraphLens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize a graph over the disk of radius `R` centered at `base`. -/
def rescaledHeight (base : E) (R : ℝ) (h : E → ℝ) (u : E) : ℝ :=
  R⁻¹ • h (base + R • u)

theorem dist_affine_scale_base (base u : E) (R : ℝ) (hR : 0 ≤ R) :
    dist (base + R • u) base = R * ‖u‖ := by
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR]

/-- Scaling the domain and the height by reciprocal factors preserves every
Lipschitz constant, in particular the near-flat constant `1/2`. -/
theorem rescaledHeight_lipschitz (base : E) (R : ℝ) (hR : 0 < R)
    (h : E → ℝ) {K : NNReal} (hh : LipschitzWith K h) :
    LipschitzWith K (rescaledHeight base R h) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (R⁻¹ • h (base + R • u)) (R⁻¹ • h (base + R • v)) ≤ _
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    R⁻¹ * dist (h (base + R • u)) (h (base + R • v)) ≤
        R⁻¹ * (K * dist (base + R • u) (base + R • v)) :=
      mul_le_mul_of_nonneg_left (hh.dist_le_mul _ _) (inv_nonneg.mpr hR.le)
    _ = K * dist u v := by
      rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]
      field_simp [hR.ne']

/-- Actual graph data on a disk of arbitrary positive radius become a unit
graph lens. Boundary equality and interior separation are transported rather
than postulated again. -/
def rescaledLens (base : E) (R : ℝ) (hR : 0 < R)
    (lower upper : E → ℝ)
    (hlower : LipschitzWith (1 / 2) lower)
    (hupper : LipschitzWith (1 / 2) upper)
    (hboundary : ∀ x : E, dist x base = R → lower x = upper x)
    (hinterior : ∀ x : E, dist x base < R → lower x < upper x) : GraphLens E where
  lower := rescaledHeight base R lower
  upper := rescaledHeight base R upper
  lower_lipschitz := rescaledHeight_lipschitz base R hR lower hlower
  upper_lipschitz := rescaledHeight_lipschitz base R hR upper hupper
  boundary_eq u hu := by
    unfold rescaledHeight
    rw [hboundary (base + R • u) (by rw [dist_affine_scale_base base u R hR.le, hu,
      mul_one])]
  interior_lt u hu := by
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hR)
    apply hinterior
    rw [dist_affine_scale_base base u R hR.le]
    nlinarith

end GraphLens
end ExtendibilityPaper.Geometry.MicroRecipe
