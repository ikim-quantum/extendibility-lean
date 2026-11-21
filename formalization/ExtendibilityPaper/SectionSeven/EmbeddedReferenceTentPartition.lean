import ExtendibilityPaper.SectionSeven.EmbeddedReferenceTentSlice
import ExtendibilityPaper.Geometry.RoundSpherePartition

/-!
# A coloured tent partition on the boundary of a slice, at its tame radius

Manuscript reference: the functions `q_y`, the net `S` and the colours
`S_1, …, S_n` in the proof of Theorem `thm:geom_circuit`.

The boundary of a region with two-sided tangent balls of radius `R` is a
compact metric space for the ambient distance. A tent at a boundary point
`y` is the minimum of the tangential tent `2a - ‖π_y(x - y)‖` and the radial
cut-off `2a + R/60 - |x - y|`, clipped at zero. It is `1`-Lipschitz for the
ambient distance, so no chart comparison is needed, and in the chart at its
own center it is exactly `max 0 (2a - ‖v‖)` on the disc of radius `7R/40`.
A separated net of spacing `a = R/12` with the dimension-only colouring of
the library gives total weight at least `a` and bounded overlap.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ} {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R a : ℝ}

/-- The boundary of the region, with the ambient distance. -/
abbrev Bdry (Y : Set (Ambient d)) := ↥(frontier Y)

theorem norm_horizontalProjection_le {n : Ambient d} (hn : ‖n‖ = 1) (v : Ambient d) :
    ‖horizontalProjection n v‖ ≤ ‖v‖ := by
  rw [horizontalProjection_apply]
  apply le_of_sq_le_sq_of_nonneg (norm_nonneg _)
  have hc : inner ℝ v n = inner ℝ n v := real_inner_comm _ _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs, hc]
  nlinarith [sq_nonneg (inner ℝ n v)]

/-- The tent at the boundary point `y`: tangential tent of radius `2a`, cut
off radially at `2a + R/60`. -/
def sliceTent (ν : Ambient d → Ambient d) (R a : ℝ) (y x : Bdry Y) : ℝ :=
  max 0 (min (2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖)
    (2*a + R/60 - dist x y))

theorem sliceTent_nonneg (y x : Bdry Y) : 0 ≤ sliceTent ν R a y x := le_max_left _ _

theorem dist_lt_of_sliceTent_pos {y x : Bdry Y} (hpos : 0 < sliceTent ν R a y x) :
    dist x y < 2*a + R/60 := by
  by_contra hge
  push Not at hge
  have hmin : min (2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖)
      (2*a + R/60 - dist x y) ≤ 0 := (min_le_right _ _).trans (by linarith)
  have : sliceTent ν R a y x = 0 := max_eq_left hmin
  linarith

theorem le_sliceTent {y x : Bdry Y} (hν : ‖ν y.val‖ = 1) (hR : 0 ≤ R)
    (hd : dist x y ≤ a) : a ≤ sliceTent ν R a y x := by
  have hp := norm_horizontalProjection_le hν (x.val - y.val)
  have hxy : dist x y = ‖x.val - y.val‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  apply le_max_of_le_right
  apply le_min <;> linarith

/-- The tent is `1`-Lipschitz for the ambient distance on the boundary. -/
theorem sliceTent_lipschitz {y : Bdry Y} (hν : ‖ν y.val‖ = 1) :
    LipschitzWith 1 (sliceTent (Y := Y) ν R a y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  unfold sliceTent
  have hA : |(2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖) -
      (2*a - ‖horizontalProjection (ν y.val) (x'.val - y.val)‖)| ≤ dist x x' := by
    have h1 := abs_norm_sub_norm_le (horizontalProjection (ν y.val) (x.val - y.val))
      (horizontalProjection (ν y.val) (x'.val - y.val))
    have h2 : horizontalProjection (ν y.val) (x.val - y.val) -
        horizontalProjection (ν y.val) (x'.val - y.val) =
        horizontalProjection (ν y.val) (x.val - x'.val) := by
      rw [← map_sub]
      congr 1
      abel
    rw [h2] at h1
    have h3 := norm_horizontalProjection_le hν (x.val - x'.val)
    rw [sub_sub_sub_cancel_left, abs_sub_comm, Subtype.dist_eq, dist_eq_norm]
    linarith
  have hB : |(2*a + R/60 - dist x y) - (2*a + R/60 - dist x' y)| ≤ dist x x' := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le x x' y
  have h1 := abs_max_sub_max_le_max (0:ℝ)
    (min (2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖) (2*a + R/60 - dist x y)) 0
    (min (2*a - ‖horizontalProjection (ν y.val) (x'.val - y.val)‖) (2*a + R/60 - dist x' y))
  have h2 := abs_min_sub_min_le_max
    (2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖) (2*a + R/60 - dist x y)
    (2*a - ‖horizontalProjection (ν y.val) (x'.val - y.val)‖) (2*a + R/60 - dist x' y)
  rw [sub_self, abs_zero] at h1
  exact (h1.trans (max_le (abs_nonneg _) le_rfl)).trans (h2.trans (max_le hA hB))

/-- The boundary point over a tangent vector of the chart disc. -/
def chartPoint (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) : Bdry Y :=
  ⟨slicePoint h y.property v.val, slicePoint_mem_frontier h y.property v.property⟩

theorem chartPoint_sub (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) :
    (chartPoint h y v).val - y.val =
      (v.val : Ambient d) + sliceHeight h y.property (v.val : Ambient d) • ν y.val := by
  change y.val + (v.val : Ambient d) + sliceHeight h y.property (v.val : Ambient d) • ν y.val -
    y.val = _
  abel

theorem slice_height_bound (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) :
    39 * R * |sliceHeight h y.property (v.val : Ambient d)| ≤ 20 * ‖(v.val : Ambient d)‖^2 :=
  ((h.exists_localGraph y.property).choose_spec.1 _ (inner_coe_normal v.val)
    (coe_norm_le v.property)).2.1

/-- **The tent in its own chart.** On the chart disc of radius `7R/40` the
tent at `y` is the round tent `max 0 (2a - ‖v‖)`, for every `2a ≤ R/6`. -/
theorem sliceTent_chartPoint (h : TwoSidedBalls Y ν R) (y : Bdry Y) (ha : 2*a ≤ R/6)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) :
    sliceTent ν R a y (chartPoint h y v) = max 0 (2*a - ‖v.val‖) := by
  have hR := h.pos
  have hν := h.unit y.val y.property
  set g := sliceHeight h y.property (v.val : Ambient d) with hg
  have hsub := chartPoint_sub h y v
  have hin : inner ℝ (ν y.val) (v.val : Ambient d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.val.property
  have hproj : horizontalProjection (ν y.val) ((chartPoint h y v).val - y.val) =
      (v.val : Ambient d) := by
    rw [hsub, horizontalProjection_apply, inner_add_right, hin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hν]
    module
  have hvn : ‖(v.val : Ambient d)‖ = ‖v.val‖ := rfl
  have hdist : dist (chartPoint h y v) y ≤ ‖v.val‖ + |g| := by
    rw [Subtype.dist_eq, dist_eq_norm, hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, hvn]
  unfold sliceTent
  rw [hproj, hvn]
  rcases le_or_gt ‖v.val‖ (2*a) with hle | hgt
  · have hb := slice_height_bound h y v
    rw [hvn] at hb
    have hv0 : 0 ≤ ‖v.val‖ := norm_nonneg _
    have hv2 : ‖v.val‖^2 ≤ (R/6)^2 := pow_le_pow_left₀ hv0 (hle.trans ha) 2
    have hgR : |g| ≤ R/60 := by
      have h1 : 39 * R * |g| ≤ 39 * R * (R/60) := by nlinarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    rw [min_eq_left (by linarith)]
  · rw [max_eq_left (by linarith : 2*a - ‖v.val‖ ≤ 0)]
    exact max_eq_left ((min_le_left _ _).trans (by linarith))

/-- The chart parametrization of the boundary is `51/50`-Lipschitz. -/
theorem chartPoint_dist_le (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v₁ v₂ : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) :
    dist (chartPoint h y v₂) (chartPoint h y v₁) ≤ (51/50) * dist v₂ v₁ := by
  have h₁ := slice_inPatch h y.property v₁.property
  have h₂ := slice_inPatch h y.property v₂.property
  have hslope := slice_slope h y.property v₁.property v₂.property
  have hU : dist v₂ v₁ = ‖(v₂.val : Ambient d) - (v₁.val : Ambient d)‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    rfl
  have e : (chartPoint h y v₂).val - (chartPoint h y v₁).val =
      ((v₂.val : Ambient d) - (v₁.val : Ambient d)) +
        (sliceHeight h y.property (v₂.val : Ambient d) -
          sliceHeight h y.property (v₁.val : Ambient d)) • ν y.val := by
    change slicePoint h y.property v₂.val - slicePoint h y.property v₁.val = _
    unfold slicePoint
    module
  rw [Subtype.dist_eq, dist_eq_norm, e, hU]
  apply le_of_sq_le_sq_of_nonneg (by positivity)
  rw [h.patch_norm_sq y.property h₁ h₂]
  have hs2 : |sliceHeight h y.property (v₂.val : Ambient d) -
      sliceHeight h y.property (v₁.val : Ambient d)|^2 ≤
      ((2/11) * ‖(v₂.val : Ambient d) - (v₁.val : Ambient d)‖)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) hslope 2
  nlinarith [sq_nonneg ‖(v₂.val : Ambient d) - (v₁.val : Ambient d)‖]

/-- Chart points lie within `22R/125` of the center. -/
theorem chartPoint_dist_center (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) :
    dist (chartPoint h y v) y ≤ 22*R/125 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact h.patch_dist y.property (slice_inPatch h y.property v.property)

theorem bdry_compactSpace (hY : Bornology.IsBounded Y) : CompactSpace (Bdry Y) :=
  isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hY.closure.subset frontier_subset_closure))

/-- **The coloured tent partition at spacing `R/12`.** A finite net of
boundary points, coloured with the dimension-only number of colours so that
equal colours are `16a` apart, whose tents are nonnegative and `1`-Lipschitz,
have total at least `a = R/12` and at most `packingBound d 32` active terms
at each boundary point. -/
theorem exists_slice_partition (h : TwoSidedBalls Y ν R) (hY : Bornology.IsBounded Y) :
    ∃ centers : Finset (Bdry Y), ∃ color : centers → Fin (packingBound d 32),
      (∀ i j : centers, i ≠ j → color i = color j →
        16*(R/12) ≤ dist (i : Bdry Y) (j : Bdry Y)) ∧
      (∀ (i : centers) (x : Bdry Y), 0 ≤ sliceTent ν R (R/12) (i : Bdry Y) x) ∧
      (∀ x : Bdry Y, R/12 ≤
        weightTotal (fun i : centers => sliceTent ν R (R/12) (i : Bdry Y)) x) ∧
      (∀ x : Bdry Y,
        (activeWeights (fun i : centers => sliceTent ν R (R/12) (i : Bdry Y)) x).card ≤
          packingBound d 32) ∧
      ∀ i : centers, LipschitzWith 1 (sliceTent (Y := Y) ν R (R/12) (i : Bdry Y)) := by
  classical
  have hR := h.pos
  have ha : 0 < R/12 := by positivity
  have : CompactSpace (Bdry Y) := bdry_compactSpace hY
  have hcharts : ∀ x ∈ (Set.univ : Set (Bdry Y)),
      ∃ e : Metric.ball x (16*(R/12)) → Ambient d, ∃ center : Ambient d,
        (∀ u v, dist u v ≤ 1 * dist (e u) (e v)) ∧
        ∀ u, dist (e u) center ≤ 16*(R/12) := by
    intro x _
    refine ⟨fun u ↦ u.val.val, x.val, ?_, ?_⟩
    · intro u v
      simp only [one_mul, Subtype.dist_eq, le_refl]
    · intro u
      exact u.property.le
  obtain ⟨centers, _, hsep, hcover, hcount, ⟨color, hcolor⟩, _⟩ :=
    exists_net_and_layers_of_local_bilipschitz_charts d isCompact_univ ha
      (by positivity : 0 < 16*(R/12)) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤32)
      (by nlinarith : 16*(R/12) ≤ 32*((R/12)/1)) hcharts
  let q : centers → Bdry Y → ℝ := fun i => sliceTent ν R (R/12) (i : Bdry Y)
  have hnonneg : ∀ i x, 0 ≤ q i x := fun i x => sliceTent_nonneg _ _
  refine ⟨centers, color, hcolor, hnonneg, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := hcover x (mem_univ x)
    let i : centers := ⟨y, hy⟩
    have hi : R/12 ≤ q i x := le_sliceTent (h.unit y.val y.property) hR.le hxy.le
    exact hi.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j x) (Finset.mem_univ i))
  · intro x
    calc
      _ ≤ (Finset.univ.filter (fun i : centers ↦ dist x (i : Bdry Y) < 16*(R/12))).card := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have hne : q i x ≠ 0 := (Finset.mem_filter.mp hi).2
        have hp : 0 < q i x := lt_of_le_of_ne (hnonneg i x) (Ne.symm hne)
        have hdist := dist_lt_of_sliceTent_pos hp
        linarith
      _ = (centers.filter (fun y ↦ dist x y < 16*(R/12))).card := by
        change (centers.attach.filter
          (fun i : centers ↦ dist x (i : Bdry Y) < 16*(R/12))).card = _
        rw [Finset.filter_attach (fun y : Bdry Y ↦ dist x y < 16*(R/12)) centers,
          Finset.card_map, Finset.card_attach]
      _ ≤ _ := hcount x (mem_univ x)
  · intro i
    exact sliceTent_lipschitz (h.unit (i : Bdry Y).val (i : Bdry Y).property)

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceTent_lipschitz,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceTent_chartPoint,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.chartPoint_dist_le,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_slice_partition] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
