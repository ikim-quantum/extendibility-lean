import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.TameGrowthLocalGraph

/-! # Normal coordinates for an arbitrary codimension-one linear isometry

The normal is obtained from the actual orthogonal complement of the image.
The resulting horizontal isometry factors the given embedding exactly. No
orientation, normal, or coordinate equivalence is supplied as a hypothesis.
The statements include the zero-dimensional horizontal space.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {n : ℕ}

/-- A codimension-one Euclidean isometry has an actual unit normal. -/
theorem exists_unit_normal_of_linearIsometry
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1)) :
    ∃ q : Ambient (n + 1), ‖q‖ = 1 ∧
      q ∈ v.toLinearMap.rangeᗮ := by
  have hrange : Module.finrank ℝ v.toLinearMap.range = n := by
    simpa only [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_of_inj v.injective
  have horth : Module.finrank ℝ v.toLinearMap.rangeᗮ = 1 := by
    have h := v.toLinearMap.range.finrank_add_finrank_orthogonal
    rw [hrange, finrank_euclideanSpace_fin] at h
    omega
  let : Nontrivial v.toLinearMap.rangeᗮ :=
    Module.finrank_pos_iff.mp (by rw [horth]; norm_num)
  obtain ⟨q, hq⟩ := exists_norm_eq v.toLinearMap.rangeᗮ (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨q.val, hq, q.property⟩

/-- Every vector in the given image lies in its normal hyperplane. -/
theorem linearIsometry_mem_normalHyperplane
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hq : q ∈ v.toLinearMap.rangeᗮ) (x : Ambient n) :
    v x ∈ normalHyperplane q := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  exact Submodule.inner_left_of_mem_orthogonal
    (show v x ∈ v.toLinearMap.range from ⟨x, rfl⟩) hq

/-- The actual image of a codimension-one isometry is the whole normal
hyperplane, including when the horizontal dimension is zero. -/
theorem linearIsometry_range_eq_normalHyperplane
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hqunit : ‖q‖ = 1)
    (hq : q ∈ v.toLinearMap.rangeᗮ) :
    v.toLinearMap.range = normalHyperplane q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact linearIsometry_mem_normalHyperplane v hq x
  · rw [LinearMap.finrank_range_of_inj v.injective,
      finrank_euclideanSpace_fin, finrank_normalHyperplane q hqunit]
    omega

/-- Reinterpret the original embedding as an isometry onto its entire
normal hyperplane, without changing any physical vector. -/
def linearIsometryNormalEquiv
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hqunit : ‖q‖ = 1)
    (hq : q ∈ v.toLinearMap.rangeᗮ) :
    Ambient n ≃ₗᵢ[ℝ] normalHyperplane q := by
  let w : Ambient n →ₗᵢ[ℝ] normalHyperplane q :=
    { v.toLinearMap.codRestrict (normalHyperplane q)
        (linearIsometry_mem_normalHyperplane v hq) with
      norm_map' x := v.norm_map x }
  apply LinearIsometryEquiv.ofSurjective w
  intro y
  have hy : y.val ∈ v.toLinearMap.range := by
    rw [linearIsometry_range_eq_normalHyperplane v hqunit hq]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

@[simp] theorem linearIsometryNormalEquiv_apply_coe
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hqunit : ‖q‖ = 1)
    (hq : q ∈ v.toLinearMap.rangeᗮ) (x : Ambient n) :
    (linearIsometryNormalEquiv v hqunit hq x : Ambient (n + 1)) = v x := rfl

theorem linearIsometryNormalEquiv_factorization
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hqunit : ‖q‖ = 1)
    (hq : q ∈ v.toLinearMap.rangeᗮ) :
    (normalHyperplane q).subtypeₗᵢ.comp
      (linearIsometryNormalEquiv v hqunit hq).toLinearIsometry = v := by
  ext x
  rfl

/-- In the resulting orthogonal frame, the given physical horizontal
embedding is literally the zero-height coordinate slice. -/
@[simp] theorem normalFrame_linearIsometryNormalEquiv
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1))
    {q : Ambient (n + 1)} (hqunit : ‖q‖ = 1)
    (hq : q ∈ v.toLinearMap.rangeᗮ) (x : Ambient n) :
    normalFrame q hqunit (linearIsometryNormalEquiv v hqunit hq x, 0) = v x := by
  simp

/-- Every horizontal isometry appearing in a raw microscopic recipe
admits exact normal-frame coordinates, with no additional premise. -/
theorem exists_codimensionOne_normalFrame
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n + 1)) :
    ∃ q : Ambient (n + 1), ‖q‖ = 1 ∧
      ∃ L : Ambient n ≃ₗᵢ[ℝ] normalHyperplane q,
        (normalHyperplane q).subtypeₗᵢ.comp L.toLinearIsometry = v := by
  obtain ⟨q, hqunit, hq⟩ := exists_unit_normal_of_linearIsometry v
  exact ⟨q, hqunit, linearIsometryNormalEquiv v hqunit hq,
    linearIsometryNormalEquiv_factorization v hqunit hq⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.exists_unit_normal_of_linearIsometry,
      ``ExtendibilityPaper.Geometry.linearIsometry_mem_normalHyperplane,
      ``ExtendibilityPaper.Geometry.linearIsometry_range_eq_normalHyperplane,
      ``ExtendibilityPaper.Geometry.linearIsometryNormalEquiv,
      ``ExtendibilityPaper.Geometry.linearIsometryNormalEquiv_factorization,
      ``ExtendibilityPaper.Geometry.normalFrame_linearIsometryNormalEquiv,
      ``ExtendibilityPaper.Geometry.exists_codimensionOne_normalFrame] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
