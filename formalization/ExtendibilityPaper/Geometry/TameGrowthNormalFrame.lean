import ExtendibilityPaper.Geometry.TameGrowthProjection

/-!
# Actual orthogonal normal coordinates

A unit normal splits the physical inner-product space into its orthogonal
hyperplane and a real height coordinate. The product uses its usual maximum
norm, so the coordinate inverse is contractive and the forward frame has
norm at most two. No graph-gate or recipe data are assumed.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal normal coordinates in the physical ambient vector space. -/
def normalFrame (n : E) (hn : ‖n‖ = 1) : (normalHyperplane n × ℝ) ≃L[ℝ] E where
  toFun z := (z.1 : E) + z.2 • n
  invFun x := (projectionToHyperplane n hn x, inner ℝ n x)
  left_inv z := by
    have hz : inner ℝ n (z.1 : E) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp [coe_projectionToHyperplane, horizontalProjection_apply, hz, hn]
    · simp [inner_add_right, inner_smul_right, hz, hn]
  right_inv x := by
    simp [coe_projectionToHyperplane, horizontalProjection_apply]
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' t z := by
    simp [smul_add, smul_smul]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).add
    (continuous_snd.smul continuous_const)
  continuous_invFun := (projectionToHyperplane n hn).continuous.prodMk
    (innerSL ℝ n).continuous

@[simp]
theorem normalFrame_apply (n : E) (hn : ‖n‖ = 1) (z : normalHyperplane n × ℝ) :
    normalFrame n hn z = (z.1 : E) + z.2 • n := rfl

@[simp]
theorem normalFrame_symm_apply (n : E) (hn : ‖n‖ = 1) (x : E) :
    (normalFrame n hn).symm x = (projectionToHyperplane n hn x, inner ℝ n x) := rfl

/-- The horizontal coordinate is the orthogonal projection exactly. -/
@[simp]
theorem projectionToHyperplane_normalFrame (n : E) (hn : ‖n‖ = 1)
    (z : normalHyperplane n × ℝ) :
    projectionToHyperplane n hn (normalFrame n hn z) = z.1 :=
  congrArg Prod.fst ((normalFrame n hn).symm_apply_apply z)

/-- The height coordinate is the signed inner product with the unit normal. -/
@[simp]
theorem inner_normalFrame (n : E) (hn : ‖n‖ = 1) (z : normalHyperplane n × ℝ) :
    inner ℝ n (normalFrame n hn z) = z.2 :=
  congrArg Prod.snd ((normalFrame n hn).symm_apply_apply z)

/-- Horizontal coordinates retain their actual ambient distances. -/
theorem normalFrame_horizontal_isometry (n : E) (hn : ‖n‖ = 1) :
    Isometry (fun v : normalHyperplane n => normalFrame n hn (v, 0)) := by
  apply Isometry.of_dist_eq
  intro v w
  simp only [normalFrame_apply, zero_smul, add_zero]
  rfl

/-- A unit step in the vertical coordinate has unit ambient length. -/
theorem normalFrame_vertical_unit (n : E) (hn : ‖n‖ = 1) :
    ‖normalFrame n hn (0, 1)‖ = 1 := by
  simpa using hn

/-- Orthogonal projection is contractive in the ambient norm. -/
theorem projectionToHyperplane_norm_le (n : E) (hn : ‖n‖ = 1) (x : E) :
    ‖projectionToHyperplane n hn x‖ ≤ ‖x‖ := by
  have hsq : ‖horizontalProjection n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [horizontalProjection_apply, norm_sub_sq_real, inner_smul_right,
      real_inner_comm x n, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (inner ℝ n x)]
  change ‖horizontalProjection n x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (horizontalProjection n x), norm_nonneg x]

/-- In the maximum product norm, the normal frame has norm at most two. -/
theorem normalFrame_norm_le (n : E) (hn : ‖n‖ = 1) (z : normalHyperplane n × ℝ) :
    ‖normalFrame n hn z‖ ≤ 2 * ‖z‖ := by
  calc
    ‖normalFrame n hn z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      simpa only [normalFrame_apply, norm_smul, hn, mul_one, Submodule.norm_coe] using
        norm_add_le (z.1 : E) (z.2 • n)
    _ ≤ 2 * ‖z‖ := by linarith [norm_fst_le z, norm_snd_le z]

/-- Both orthogonal coordinates are bounded by the physical ambient norm. -/
theorem normalFrame_symm_norm_le (n : E) (hn : ‖n‖ = 1) (x : E) :
    ‖(normalFrame n hn).symm x‖ ≤ ‖x‖ := by
  rw [normalFrame_symm_apply, norm_prod_le_iff]
  refine ⟨projectionToHyperplane_norm_le n hn x, ?_⟩
  simpa only [hn, one_mul] using norm_inner_le_norm (𝕜 := ℝ) n x

/-- Physical displacement bounds the displacement in normal coordinates. -/
theorem normalFrame_symm_dist_le (n : E) (hn : ‖n‖ = 1) (x y : E) :
    dist ((normalFrame n hn).symm x) ((normalFrame n hn).symm y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using normalFrame_symm_norm_le n hn (x - y)

/-- Normal-coordinate displacement controls physical displacement by factor two. -/
theorem normalFrame_dist_le (n : E) (hn : ‖n‖ = 1) (z w : normalHyperplane n × ℝ) :
    dist (normalFrame n hn z) (normalFrame n hn w) ≤ 2 * dist z w := by
  simpa only [dist_eq_norm, ← map_sub] using normalFrame_norm_le n hn (z - w)

end ExtendibilityPaper.Geometry
