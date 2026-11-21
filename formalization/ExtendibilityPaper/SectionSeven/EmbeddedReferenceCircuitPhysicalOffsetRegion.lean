import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitOffset

/-!
# Outward offsets of a region keep their tangent balls

Manuscript reference: the shells `C = N^{[0,r₁)}` and `D = N^{[r₁,2r₁)}` of
Proposition `prop:collar-recovery`, and the role of the lower curvature bound
`-(2r₁)⁻¹ g ≤ K` there.

`Y` is closed with two-sided tangent balls of radius `R`, and its outer
tangent balls exist up to a radius `S ≥ R`. For `0 ≤ t < R` with
`R + t ≤ S`, the closed `t`-neighbourhood of `Y` has boundary
`{q + t • ν q}`, inner tangent balls of radius `R` and outer tangent balls of
radius `R`. The outer buffer of width `S - R` is what is consumed: at
`S = 2R` every offset up to `t < R` keeps tangent balls of the same radius
`R`.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A tangent ball contains the tangent balls of smaller radius. -/
theorem tangent_ball_mono {q n : E} (hn : ‖n‖ = 1) {s S : ℝ} (hsS : s ≤ S) :
    ball (q + s • n) s ⊆ ball (q + S • n) S := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have h1 := dist_triangle x (q + s • n) (q + S • n)
  have h2 : dist (q + s • n) (q + S • n) = S - s := by
    rw [dist_eq_norm]
    have e : q + s • n - (q + S • n) = (s - S) • n := by module
    rw [e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  linarith

variable {Y : Set E} {ν : E → E} {R S : ℝ}

omit [InnerProductSpace ℝ E] in
/-- A point of the closed `t`-neighbourhood has distance at most `t`. -/
theorem infDist_le_of_mem_cthickening {x : E} {t : ℝ} (ht : 0 ≤ t)
    (h : x ∈ cthickening t Y) : infDist x Y ≤ t :=
  ENNReal.toReal_le_of_le_ofReal ht (mem_cthickening_iff.mp h)

/-- **The distance of an outward offset.** Below the outer tangent radius the
offset `q + s • ν q` has distance exactly `s` from the region. -/
theorem TwoSidedBalls.infDist_offset (h : TwoSidedBalls Y ν R) (hYc : IsClosed Y)
    (hout : ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {q : E} (hq : q ∈ frontier Y) {s : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) :
    infDist (q + s • ν q) Y = s := by
  have hqY : q ∈ Y := hYc.frontier_subset hq
  have hd : dist (q + s • ν q) q = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h.unit q hq, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs]
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hqY).trans hd.le
  · rw [le_infDist ⟨q, hqY⟩]
    intro y hy
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ ball (q + s • ν q) s := by
      rw [mem_ball, dist_comm]
      exact hlt
    exact Set.disjoint_left.mp (hout q hq) (tangent_ball_mono (h.unit q hq) hsS hmem) hy

/-- A point outside a closed region, closer to it than the outer tangent
radius, is the outward offset of a boundary point by its distance. -/
theorem TwoSidedBalls.exists_offset_eq [ProperSpace E] (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hne : Y.Nonempty)
    (hout : ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {x : E} (hx : x ∉ Y) (hd : infDist x Y < S) :
    ∃ q ∈ frontier Y, x = q + infDist x Y • ν q := by
  obtain ⟨y, hy, hxy⟩ := hYc.exists_infDist_eq_dist hne x
  obtain ⟨q, hq, s, hs, hsS, rfl⟩ := h.exists_offset_of_near hYc hx hy (hxy ▸ hd)
  refine ⟨q, hq, ?_⟩
  rw [h.infDist_offset hYc hout hq hs.le hsS.le]

open Classical in
/-- The normal field of the boundary of the closed `t`-neighbourhood: the
normal of the foot point, and zero away from that boundary. -/
def offsetNormal (Y : Set E) (ν : E → E) (t : ℝ) (x : E) : E :=
  if h : ∃ q ∈ frontier Y, x = q + t • ν q then ν h.choose else 0

theorem TwoSidedBalls.offsetNormal_offset (h : TwoSidedBalls Y ν R) {t : ℝ} (ht : |t| < R)
    {q : E} (hq : q ∈ frontier Y) : offsetNormal Y ν t (q + t • ν q) = ν q := by
  have hex : ∃ q' ∈ frontier Y, q + t • ν q = q' + t • ν q' := ⟨q, hq, rfl⟩
  have hc : hex.choose = q :=
    (h.offset_unique hq hex.choose_spec.1 ht ht hex.choose_spec.2).1.symm
  unfold offsetNormal
  rw [dite_eq_left_of_eq_true (eq_true hex), hc]

/-- The boundary of the closed `t`-neighbourhood consists of offsets by `t`. -/
theorem TwoSidedBalls.frontier_cthickening_subset [ProperSpace E] (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hne : Y.Nonempty)
    (hout : ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {t : ℝ} (ht0 : 0 ≤ t) (htS : t < S) {x : E} (hx : x ∈ frontier (cthickening t Y)) :
    ∃ q ∈ frontier Y, x = q + t • ν q := by
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0, cthickening_zero, hYc.closure_eq] at hx
    exact ⟨x, hx, by rw [← h0, zero_smul, add_zero]⟩
  · have hxC : x ∈ cthickening t Y := isClosed_cthickening.frontier_subset hx
    have hle : infDist x Y ≤ t := infDist_le_of_mem_cthickening ht0 hxC
    have hge : t ≤ infDist x Y := by
      by_contra hlt
      push Not at hlt
      have hxT : x ∈ thickening t Y := (mem_thickening_iff_infDist_lt hne).mpr hlt
      exact hx.2 (interior_maximal (thickening_subset_cthickening t Y) isOpen_thickening hxT)
    have heq : infDist x Y = t := le_antisymm hle hge
    have hxY : x ∉ Y := by
      intro hxY
      rw [infDist_zero_of_mem hxY] at heq
      linarith
    obtain ⟨q, hq, hxq⟩ := h.exists_offset_eq hYc hne hout hxY (heq ▸ htS)
    exact ⟨q, hq, by rw [← heq]; exact hxq⟩

/-- **Tangent balls of the closed `t`-neighbourhood.** If the outer tangent
balls of `Y` exist up to radius `S ≥ R + t`, the closed `t`-neighbourhood has
two-sided tangent balls of the same radius `R`, for every `0 ≤ t < R`. -/
theorem TwoSidedBalls.cthickening [ProperSpace E] (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hne : Y.Nonempty)
    (hout : ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t < R) (htS : R + t ≤ S) :
    TwoSidedBalls (cthickening t Y) (offsetNormal Y ν t) R where
  pos := h.pos
  unit x hx := by
    obtain ⟨q, hq, rfl⟩ := h.frontier_cthickening_subset hYc hne hout ht0
      (by linarith [h.pos]) hx
    rw [h.offsetNormal_offset (by rwa [abs_of_nonneg ht0]) hq]
    exact h.unit q hq
  ballIn x hx := by
    obtain ⟨q, hq, rfl⟩ := h.frontier_cthickening_subset hYc hne hout ht0
      (by linarith [h.pos]) hx
    rw [h.offsetNormal_offset (by rwa [abs_of_nonneg ht0]) hq]
    intro w hw
    have hw' : w - t • ν q ∈ Y := by
      apply h.ballIn q hq
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have e : w - t • ν q - (q - R • ν q) = w - (q + t • ν q - R • ν q) := by abel
      rw [e]
      exact hw
    apply mem_cthickening_of_dist_le w (w - t • ν q) t Y hw'
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, h.unit q hq, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht0]
  ballOut x hx := by
    obtain ⟨q, hq, rfl⟩ := h.frontier_cthickening_subset hYc hne hout ht0
      (by linarith [h.pos]) hx
    rw [h.offsetNormal_offset (by rwa [abs_of_nonneg ht0]) hq]
    rw [Set.disjoint_left]
    intro w hw hwC
    have hle : infDist w Y ≤ t := infDist_le_of_mem_cthickening ht0 hwC
    obtain ⟨y, hy, hwy⟩ := hYc.exists_infDist_eq_dist hne w
    have hd : dist w (q + (R + t) • ν q) < R := by
      rw [mem_ball] at hw
      have e : q + t • ν q + R • ν q = q + (R + t) • ν q := by module
      rwa [e] at hw
    have hmem : y ∈ ball (q + (R + t) • ν q) (R + t) := by
      rw [mem_ball]
      have h1 := dist_triangle y w (q + (R + t) • ν q)
      rw [dist_comm y w] at h1
      linarith
    exact Set.disjoint_left.mp (hout q hq) (tangent_ball_mono (h.unit q hq) htS hmem) hy

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.infDist_offset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.exists_offset_eq,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.frontier_cthickening_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.cthickening] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
