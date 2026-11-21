import ExtendibilityPaper.Geometry.HalfLipschitzPair

/-!
# Geometric monotonicity cannot produce small gates from `Λ(a, R)`

Manuscript reference: Proposition `prop:g_mono` and Definition
`def:Lambda-micro`.

A configuration that is weaker, in the sense of the four inclusions of
`prop:g_mono`, than a member of `Λ(a, R)` has an input region `BE` containing
two points at distance at least `R/6`. Hence no gate whose input fits in a
ball of radius `R/12` is a monotone consequence of the family at scale `R`.
Extendibility of the smaller gates used by the scale-separated circuits is
therefore not obtained from `Λ(a, R)` by geometric monotonicity.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open Geometry Geometry.MicroRecipe

variable {n : ℕ} {R : ℝ}

/-- Each sheet of a half-Lipschitz pair at scale `R` in positive base
dimension contains two points at distance at least `R/6`. -/
theorem lowerSheet_far_points (p : HalfLipschitzPair (n+1) R) :
    ∃ x ∈ p.lowerSheet, ∃ y ∈ p.lowerSheet, R/6 ≤ dist x y := by
  let u : Ambient (n+1) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hu1 : u ∈ closedBall (0 : Ambient (n+1)) 1 := by
    rw [mem_closedBall, dist_zero_right, hu]
  have hu2 : -u ∈ closedBall (0 : Ambient (n+1)) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_neg, hu]
  refine ⟨p.lower u, ⟨u, hu1, rfl⟩, p.lower (-u), ⟨-u, hu2, rfl⟩, ?_⟩
  have hs : 0 < R/6 := p.scale_pos
  have hd : dist u (-u) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu]
    norm_num
  have hL := p.lower_nearflat.dist_le_mul u hu1 (-u) hu2
  rw [hd] at hL
  have hL' : dist (normalizedSheetDeviation (R/6) p.lower p.horizontal u)
      (normalizedSheetDeviation (R/6) p.lower p.horizontal (-u)) ≤ 1 := by
    refine hL.trans (le_of_eq ?_)
    norm_num
  have hh : ‖p.horizontal u - p.horizontal (-u)‖ = 2 := by
    rw [← map_sub, LinearIsometry.norm_map, ← dist_eq_norm, hd]
  have hsplit : (R/6)⁻¹ • (p.lower u - p.lower (-u)) =
      (normalizedSheetDeviation (R/6) p.lower p.horizontal u -
        normalizedSheetDeviation (R/6) p.lower p.horizontal (-u)) +
      (p.horizontal u - p.horizontal (-u)) := by
    simp only [normalizedSheetDeviation, smul_sub]
    abel
  have hnorm : 1 ≤ ‖(R/6)⁻¹ • (p.lower u - p.lower (-u))‖ := by
    have h1 : ‖p.horizontal u - p.horizontal (-u)‖ ≤
        ‖(R/6)⁻¹ • (p.lower u - p.lower (-u))‖ +
          ‖normalizedSheetDeviation (R/6) p.lower p.horizontal u -
            normalizedSheetDeviation (R/6) p.lower p.horizontal (-u)‖ := by
      have he : p.horizontal u - p.horizontal (-u) =
          (R/6)⁻¹ • (p.lower u - p.lower (-u)) -
            (normalizedSheetDeviation (R/6) p.lower p.horizontal u -
              normalizedSheetDeviation (R/6) p.lower p.horizontal (-u)) := by
        rw [hsplit]
        abel
      rw [he]
      exact norm_sub_le _ _
    rw [hh, ← dist_eq_norm (normalizedSheetDeviation (R/6) p.lower p.horizontal u)] at h1
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← dist_eq_norm] at hnorm
  have h2 := mul_le_mul_of_nonneg_left hnorm hs.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h2
  exact h2

/-- **No small monotone consequence.** If a configuration is weaker than a
member of `Λ(a, R)` in the sense of `prop:g_mono`, its input region is not
contained in any ball of radius at most `R/12`. -/
theorem not_input_subset_ball_of_stronger (p : HalfLipschitzPair (n+1) R) {a : ℝ}
    (ha : 0 < a) {q : Configuration (Ambient (n+1+1))}
    (hq : (p.configuration a).Stronger q) (c : Ambient (n+1+1)) {ρ : ℝ} (hρ : ρ ≤ R/12) :
    ¬ q.input ⊆ ball c ρ := by
  intro hsub
  obtain ⟨x, hx, y, hy, hxy⟩ := lowerSheet_far_points p
  have hin : p.lowerSheet ⊆ q.input := by
    refine Subset.trans ?_ hq.input_subset
    rw [HalfLipschitzPair.configuration, Configuration.fromRegions_input]
    exact self_subset_thickening ha _
  have h1 : dist x c < ρ := hsub (hin hx)
  have h2 : dist y c < ρ := hsub (hin hy)
  have h3 := dist_triangle x c y
  rw [dist_comm c y] at h3
  linarith

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.lowerSheet_far_points,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.not_input_subset_ball_of_stronger] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
