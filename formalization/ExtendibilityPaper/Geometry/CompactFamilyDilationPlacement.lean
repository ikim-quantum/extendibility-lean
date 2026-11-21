import ExtendibilityPaper.Geometry.ConfinedDilationInverseCore

/-!
# Placing a compact moving family inside a confined dilation

One strict core contains all actual images of a compact family and all
prescribed bounded straight offsets. A sufficiently large outer radius
then separates the scaled family and its offsets from the fixed outer
collar. No normal, collar, or level-set hypotheses are needed for placement.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem offset_dist_le (c x : E) {u r : ℝ} {v : E}
    (hu : |u| ≤ r) (hv : ‖v‖ ≤ 1) :
    dist (x + u • v) c ≤ dist x c + r := by
  calc
    dist (x + u • v) c ≤ dist (x + u • v) x + dist x c := dist_triangle _ _ _
    _ = |u| * ‖v‖ + dist x c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ r + dist x c := add_le_add
      ((mul_le_mul_of_nonneg_left hv (abs_nonneg u)).trans (by simpa using hu)) le_rfl
    _ = dist x c + r := add_comm _ _

/-- Compactness supplies a strict common core, even when either compact
set is empty, and allows any requested lower bound for its radius. -/
theorem exists_core_radius (c : E) {K : Set P} {C : Set E}
    (hK : IsCompact K) (hC : IsCompact C) {H : P × E → E} (hH : Continuous H)
    (B : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ B < A ∧
      ∀ t ∈ K, ∀ x ∈ C, ∀ (u : ℝ) (v : E), |u| ≤ r → ‖v‖ ≤ 1 →
        dist (H (t, x) + u • v) c < A := by
  obtain ⟨D, hD, hbound⟩ := ((hK.prod hC).image hH).isBounded.subset_ball_lt
    (max 0 B) c
  refine ⟨D + r, by linarith [le_max_left (0 : ℝ) B],
    by linarith [le_max_right (0 : ℝ) B], ?_⟩
  intro t ht x hx u v hu hv
  have hxD : dist (H (t, x)) c < D := hbound ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hoff := offset_dist_le c (H (t, x)) hu hv
  linarith

omit [TopologicalSpace P] in
/-- An outer radius leaves a positive gap both beyond the dilation's
support and beyond every scaled image with its requested straight offsets. -/
theorem exists_outer_radius (c : E) {K : Set P} {C : Set E} {H : P × E → E}
    {A s Q : ℝ} (hA : 0 < A)
    (hcore : ∀ t ∈ K, ∀ x ∈ C, dist (H (t, x)) c < A)
    (hs : 1 ≤ s) (hQ : 0 < Q) :
    ∃ L : ℝ, 2 * s * A + 2 * Q < L ∧
      (∀ t ∈ K, ∀ x ∈ C, ∀ (u : ℝ) (v : E), |u| ≤ Q → ‖v‖ ≤ 1 →
        dist ((c + s • (H (t, x) - c)) + u • v) c < L - Q) ∧
      (∀ z : E, L - Q ≤ dist z c → 2 * (s * A) < dist z c) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsA : 0 < s * A := mul_pos hs0 hA
  refine ⟨2 * s * A + 2 * Q + 1, by linarith, ?_, ?_⟩
  · intro t ht x hx u v hu hv
    have hd : dist (c + s • (H (t, x) - c)) c = s * dist (H (t, x)) c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le,
        dist_eq_norm]
    have hb := offset_dist_le c (c + s • (H (t, x) - c)) hu hv
    rw [hd] at hb
    have hi := mul_lt_mul_of_pos_left (hcore t ht x hx) hs0
    linarith
  · intro z hz
    nlinarith

/-- The same core choice works for every later scale and positive outer
collar width. The scale-dependent outer ball is chosen only afterward. -/
theorem exists_core_and_outer_radii (c : E) {K : Set P} {C : Set E}
    (hK : IsCompact K) (hC : IsCompact C) {H : P × E → E} (hH : Continuous H)
    (B : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ B < A ∧
      (∀ t ∈ K, ∀ x ∈ C, ∀ (u : ℝ) (v : E), |u| ≤ r → ‖v‖ ≤ 1 →
        dist (H (t, x) + u • v) c < A) ∧
      ∀ s : ℝ, 1 ≤ s → ∀ Q : ℝ, 0 < Q →
        ∃ L : ℝ, 2 * s * A + 2 * Q < L ∧
          (∀ t ∈ K, ∀ x ∈ C, ∀ (u : ℝ) (v : E), |u| ≤ Q → ‖v‖ ≤ 1 →
            dist ((c + s • (H (t, x) - c)) + u • v) c < L - Q) ∧
          (∀ z : E, L - Q ≤ dist z c → 2 * (s * A) < dist z c) := by
  obtain ⟨A, hA, hBA, hcore⟩ := exists_core_radius c hK hC hH B hr
  refine ⟨A, hA, hBA, hcore, fun s hs Q hQ => ?_⟩
  apply exists_outer_radius c hA ?_ hs hQ
  intro t ht x hx
  simpa only [zero_smul, add_zero] using hcore t ht x hx 0 0
    (by simpa using hr) (by simp)

end ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

namespace ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The actual confined isotopy and its inverse fix the whole closed outer
collar at every time; the conclusion also covers all points farther out. -/
theorem confined_isotopy_fixed_outer_collar (c : E) {A s Q L : ℝ}
    (hA : 0 < A) (hs : 1 ≤ s) (hQ : 0 < Q)
    (hL : 2 * s * A + 2 * Q < L)
    (u : ℝ) {z : E} (hz : L - Q ≤ dist z c) :
    ConfinedDilation.isotopy c hA hs u z = z ∧
      (ConfinedDilation.isotopy c hA hs u).symm z = z := by
  have hout : 2 * (s * A) ≤ dist z c := by nlinarith
  exact ⟨ConfinedDilation.isotopy_exterior c hA hs u hout,
    ConfinedDilation.isotopy_symm_exterior c hA hs u hout⟩

end ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.offset_dist_le,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_core_radius,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_outer_radius,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_core_and_outer_radii,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.confined_isotopy_fixed_outer_collar] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
