import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

/-!
# Normal offsets of a boundary with two-sided tangent balls

Manuscript reference: the tubular neighbourhood `T` of Section `sec:macro`
and the path-distance remarks after Definition `def:inner-collar`.

For a region with tangent balls of radius `R` on both sides of its boundary,
the offset `q + t • ν q` with `|t| < R` has distance exactly `|t|` from the
boundary and `q` is its only nearest boundary point. Hence the offset map is
injective on the boundary times `(-R, R)`. Negative offsets lie in the
region and positive ones outside. Every point outside a closed region at
distance less than `η ≤ R` is an outward offset of size less than `η`.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Disjoint open balls have centers at distance at least the sum of radii. -/
theorem add_le_dist_of_disjoint_balls {c₁ c₂ : E} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (hd : Disjoint (ball c₁ r₁) (ball c₂ r₂)) : r₁ + r₂ ≤ dist c₁ c₂ := by
  by_contra hlt
  push Not at hlt
  have hsum : 0 < r₁ + r₂ := by linarith
  let θ : ℝ := r₁ / (r₁ + r₂)
  have hθ0 : 0 < θ := div_pos h1 hsum
  have hθsum : θ * (r₁ + r₂) = r₁ := div_mul_cancel₀ r₁ hsum.ne'
  have hθ1 : 0 < 1 - θ := by
    have : (1 - θ) * (r₁ + r₂) = r₂ := by rw [sub_mul, hθsum]; ring
    by_contra hneg
    push Not at hneg
    nlinarith
  let m : E := c₁ + θ • (c₂ - c₁)
  have hm1 : dist m c₁ = θ * dist c₁ c₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : m - c₁ = θ • (c₂ - c₁) := by simp only [m, add_sub_cancel_left]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, ← norm_neg (c₂ - c₁), neg_sub]
  have hm2 : dist m c₂ = (1 - θ) * dist c₁ c₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : m - c₂ = (1 - θ) • (c₁ - c₂) := by
      simp only [m]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hθ1]
  have hin1 : m ∈ ball c₁ r₁ := by
    rw [mem_ball, hm1]
    nlinarith
  have hin2 : m ∈ ball c₂ r₂ := by
    rw [mem_ball, hm2]
    have : (1 - θ) * (r₁ + r₂) = r₂ := by rw [sub_mul, hθsum]; ring
    nlinarith
  exact Set.disjoint_left.mp hd hin1 hin2

/-- A vector of length `s` whose sum with `R • n` has length at least `s + R`
is `s • n`. -/
theorem eq_smul_of_add_le_norm {w n : E} {s R : ℝ} (hn : ‖n‖ = 1) (hR : 0 < R)
    (hs : 0 ≤ s) (hw : ‖w‖ ≤ s) (h : s + R ≤ ‖w + R • n‖) : w = s • n := by
  have h2 : (s + R)^2 ≤ ‖w + R • n‖^2 := pow_le_pow_left₀ (by linarith) h 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    abs_of_pos hR] at h2
  have hw2 : ‖w‖^2 ≤ s^2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hin : s ≤ inner ℝ w n := by
    have h3 : R * s ≤ R * inner ℝ w n := by nlinarith
    exact le_of_mul_le_mul_left h3 hR
  have hz : ‖w - s • n‖^2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
      sq_abs]
    nlinarith
  have hz0 : ‖w - s • n‖ = 0 := by
    have := norm_nonneg (w - s • n)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

/-- The offset `q + t • n` towards the center of a ball of radius `R` that
avoids `p` has distance at least `t` from `p`. -/
theorem le_dist_offset_core {q p n : E} {t R : ℝ} (hn : ‖n‖ = 1) (htR : t ≤ R)
    (hfar : R ≤ dist p (q + R • n)) : t ≤ dist (q + t • n) p := by
  have h1 := dist_triangle p (q + t • n) (q + R • n)
  have h2 : dist (q + t • n) (q + R • n) = R - t := by
    rw [dist_eq_norm]
    have e : q + t • n - (q + R • n) = (t - R) • n := by module
    rw [e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [dist_comm p (q + t • n)] at h1
  linarith

/-- If moreover the distance is at most `t`, then `p = q`. -/
theorem eq_of_dist_offset_core {q p n : E} {t R : ℝ} (hn : ‖n‖ = 1) (ht : 0 < t)
    (htR : t < R) (hfar : R ≤ dist p (q + R • n)) (hnear : dist (q + t • n) p ≤ t) :
    p = q := by
  have hw : ‖q + t • n - p‖ ≤ t := by rwa [dist_eq_norm] at hnear
  have hfar' : t + (R - t) ≤ ‖(q + t • n - p) + (R - t) • n‖ := by
    have e : (q + t • n - p) + (R - t) • n = (q + R • n) - p := by module
    rw [e, ← dist_eq_norm, dist_comm]
    linarith
  have h := eq_smul_of_add_le_norm hn (by linarith : 0 < R - t) ht.le hw hfar'
  have e : p = q + t • n - (q + t • n - p) := by abel
  rw [e, h]
  abel

namespace TwoSidedBalls

variable {Y : Set E} {ν : E → E} {R : ℝ} (h : TwoSidedBalls Y ν R)
include h

/-- The side of an offset: a unit vector `n = ± ν q` with `q + t • ν q =
q + |t| • n`, whose ball of radius `R` avoids the boundary. -/
theorem exists_side {q : E} (hq : q ∈ frontier Y) (t : ℝ) :
    ∃ n : E, ‖n‖ = 1 ∧ q + t • ν q = q + |t| • n ∧
      ∀ p ∈ frontier Y, R ≤ dist p (q + R • n) := by
  rcases le_or_gt 0 t with ht | ht
  · refine ⟨ν q, h.unit q hq, by rw [abs_of_nonneg ht], fun p hp => h.le_dist_outer hp hq⟩
  · refine ⟨-ν q, by rw [norm_neg]; exact h.unit q hq, ?_, fun p hp => ?_⟩
    · rw [abs_of_neg ht, smul_neg, neg_smul, neg_neg]
    · have := h.le_dist_inner hp hq
      rwa [smul_neg, ← sub_eq_add_neg]

/-- An offset of size less than `R` has distance at least its size from
every boundary point. -/
theorem abs_le_dist_offset {q p : E} (hq : q ∈ frontier Y) (hp : p ∈ frontier Y) {t : ℝ}
    (ht : |t| ≤ R) : |t| ≤ dist (q + t • ν q) p := by
  obtain ⟨n, hn, he, hfar⟩ := h.exists_side hq t
  rw [he]
  exact le_dist_offset_core hn ht (hfar p hp)

/-- **Global uniqueness of normal offsets.** Two offsets of size less than
`R` that coincide have the same foot and the same signed size. -/
theorem offset_unique {q q' : E} (hq : q ∈ frontier Y) (hq' : q' ∈ frontier Y) {t t' : ℝ}
    (ht : |t| < R) (ht' : |t'| < R) (heq : q + t • ν q = q' + t' • ν q') :
    q = q' ∧ t = t' := by
  have hν := h.unit q hq
  have hd' : dist (q + t • ν q) q' = |t'| := by
    rw [heq, dist_eq_norm, add_sub_cancel_left, norm_smul, h.unit q' hq', mul_one,
      Real.norm_eq_abs]
  have hd : dist (q' + t' • ν q') q = |t| := by
    rw [← heq, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs]
  have h1 := h.abs_le_dist_offset hq hq' ht.le
  have h2 := h.abs_le_dist_offset hq' hq ht'.le
  rw [hd'] at h1
  rw [hd] at h2
  have habs : |t| = |t'| := le_antisymm h1 h2
  have hqq : q' = q := by
    rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
    · have ht0 : t = 0 := abs_eq_zero.mp h0.symm
      have ht0' : t' = 0 := abs_eq_zero.mp (habs ▸ h0.symm)
      rw [ht0, ht0', zero_smul, zero_smul, add_zero, add_zero] at heq
      exact heq.symm
    · obtain ⟨n, hn, he, hfar⟩ := h.exists_side hq t
      apply eq_of_dist_offset_core hn hpos ht (hfar q' hq')
      rw [← he, hd', habs]
  refine ⟨hqq.symm, ?_⟩
  rw [hqq] at heq
  have e : (t - t') • ν q = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel heq)
  rcases smul_eq_zero.mp e with h0 | h0
  · linarith
  · rw [h0, norm_zero] at hν
    norm_num at hν

/-- Inward offsets lie in the region. -/
theorem offset_mem_of_neg {q : E} (hq : q ∈ frontier Y) {t : ℝ} (ht : t < 0)
    (htR : -(2*R) < t) : q + t • ν q ∈ Y := by
  apply h.ballIn q hq
  rw [mem_ball, dist_eq_norm]
  have e : q + t • ν q - (q - R • ν q) = (t + R) • ν q := by module
  rw [e, norm_smul, h.unit q hq, mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- Outward offsets lie outside the region. -/
theorem offset_not_mem_of_pos {q : E} (hq : q ∈ frontier Y) {t : ℝ} (ht : 0 < t)
    (htR : t < 2*R) : q + t • ν q ∉ Y := by
  intro hmem
  refine Set.disjoint_left.mp (h.ballOut q hq) ?_ hmem
  rw [mem_ball, dist_eq_norm]
  have e : q + t • ν q - (q + R • ν q) = (t - R) • ν q := by module
  rw [e, norm_smul, h.unit q hq, mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- **Coverage by outward offsets.** A point outside a closed region, within
distance less than `η` of it, is an outward offset of size less than `η`. -/
theorem exists_offset_of_near [ProperSpace E] (hYc : IsClosed Y) {z y : E} {η : ℝ}
    (hz : z ∉ Y) (hy : y ∈ Y) (hzy : dist z y < η) :
    ∃ q ∈ frontier Y, ∃ s : ℝ, 0 < s ∧ s < η ∧ z = q + s • ν q := by
  have hR := h.pos
  obtain ⟨q, hqY, hq⟩ := hYc.exists_infDist_eq_dist ⟨y, hy⟩ z
  have hmin : ∀ w ∈ Y, dist z q ≤ dist z w := fun w hw => hq ▸ infDist_le_dist_of_mem hw
  have hs : 0 < dist z q := dist_pos.mpr (fun he => hz (he ▸ hqY))
  have hsη : dist z q < η := (hmin y hy).trans_lt hzy
  have hfront : q ∈ frontier Y := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hqY, ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c := min (1 : ℝ) (ε / (2 * dist z q))
    have hc0 : 0 < c := lt_min one_pos (by positivity)
    have hc1 : c ≤ 1 := min_le_left _ _
    have hc2 : c * dist z q ≤ ε/2 := by
      have hle : c ≤ ε / (2 * dist z q) := min_le_right _ _
      calc c * dist z q ≤ ε / (2 * dist z q) * dist z q :=
            mul_le_mul_of_nonneg_right hle hs.le
        _ = ε/2 := by field_simp
    refine ⟨q + c • (z - q), ?_, ?_⟩
    · intro hmem
      have hd : dist z (q + c • (z - q)) = (1 - c) * dist z q := by
        rw [dist_eq_norm, dist_eq_norm]
        have he : z - (q + c • (z - q)) = (1 - c) • (z - q) := by module
        rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have := hmin _ hmem
      rw [hd] at this
      nlinarith
    · rw [dist_eq_norm]
      have he : q - (q + c • (z - q)) = -(c • (z - q)) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, ← dist_eq_norm]
      linarith
  have hdisj : Disjoint (ball z (dist z q)) (ball (q - R • ν q) R) := by
    rw [Set.disjoint_left]
    intro w hw hwin
    have h1 := hmin w (h.ballIn q hfront hwin)
    have h2 : dist w z < dist z q := hw
    rw [dist_comm] at h2
    linarith
  have hsum := add_le_dist_of_disjoint_balls hs hR hdisj
  rw [dist_eq_norm z (q - R • ν q)] at hsum
  have e : z - (q - R • ν q) = (z - q) + R • ν q := by abel
  rw [e] at hsum
  have hw := eq_smul_of_add_le_norm (h.unit q hfront) hR hs.le
    (by rw [← dist_eq_norm]) hsum
  refine ⟨q, hfront, dist z q, hs, hsη, ?_⟩
  rw [← hw]
  abel

end TwoSidedBalls

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.abs_le_dist_offset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.offset_unique,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.offset_mem_of_neg,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.offset_not_mem_of_pos,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.exists_offset_of_near] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
