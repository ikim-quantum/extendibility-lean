import ExtendibilityPaper.SectionSeven.EmbeddedReferenceTentSchedule
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitOffset
import ExtendibilityPaper.Geometry.TameGrowthChartMargins

/-!
# Chart margins for the scheduled gates of a slice

Manuscript reference: the two-microscopic-radius buffers in the proof of
Theorem `thm:geom_circuit`.

The offset chart of a slice at a boundary point has a `2`-Lipschitz inverse
and satisfies the slab inverse bound for every sheet of slope `1/48`. Hence a
point within `micro` of a sheet image is a normal offset `q + t • ν q` of a
chart point `q`, with `t` within `2 micro` of the sheet height. A boundary
point where a tent is positive is a chart point over the disc of radius
`R/6`. Every support point of a scheduled gate is a normal offset of size at
most `R/128` of a chart point.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ}

namespace NormalOffsetChart

variable {n : Ambient d} {radius depth : ℝ} (c : NormalOffsetChart n radius depth)

/-- The inverse of the global chart is `2`-Lipschitz. -/
theorem homeo_symm_lipschitz : LipschitzWith 2 c.homeo.symm := by
  have hG : LipschitzWith 2 (globalNormalChartHomeomorph n c.unit 0 c.radius_pos
      c.depth_nonneg c.map (c := 11/24) (by norm_num) c.displacement).symm := by
    apply (globalNormalChartHomeomorph_symm_lipschitz n c.unit 0 c.radius_pos
      c.depth_nonneg c.map (by norm_num : (11/24 : ℝ≥0) < 1) c.displacement).weaken
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_inv, NNReal.coe_sub (show (11/24 : ℝ≥0) ≤ 1 from le_of_lt (by norm_num))]
    norm_num
  apply LipschitzWith.of_dist_le_mul
  intro x z
  exact (normalFrame_symm_dist_le n c.unit _ _).trans (hG.dist_le_mul x z)

/-- The slab inverse bound of the chart, in coordinates based at a sheet of
slope `1/48`. -/
theorem slabInverseBound (w : normalHyperplane n → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (0 : normalHyperplane n) radius)) :
    SlabInverseBound c.homeo w 0 radius depth := by
  intro p q hpbase hpdepth hqbase hqdepth
  have hpbox : ((p.1, w p.1 + p.2) : normalHyperplane n × ℝ) ∈
      closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth :=
    ⟨hpbase, abs_le.mp hpdepth⟩
  have hqbox : ((q.1, w q.1 + q.2) : normalHyperplane n × ℝ) ∈
      closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth :=
    ⟨hqbase, abs_le.mp hqdepth⟩
  rw [c.homeo_eq hpbox, c.homeo_eq hqbox]
  have hd0 : 0 ≤ dist p q := dist_nonneg
  have ha : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hb : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hweight : dist (w p.1) (w q.1) ≤ (1/48) * dist p q := by
    have h := hw.dist_le_mul p.1 hpbase q.1 hqbase
    have hcoe : ((1/48 : ℝ≥0) : ℝ) = 1/48 := by norm_num
    rw [hcoe] at h
    linarith
  have hshift : dist ((p.1, w p.1 + p.2) : normalHyperplane n × ℝ) (q.1, w q.1 + q.2) ≤
      (49/48) * dist p q := by
    rw [Prod.dist_eq]
    apply max_le
    · change dist p.1 q.1 ≤ _
      linarith
    · have h := dist_add_add_le (w p.1) p.2 (w q.1) q.2
      change dist (w p.1 + p.2) (w q.1 + q.2) ≤ _
      linarith
  have herror : dist
      (c.map (p.1, w p.1 + p.2) - normalFrame n c.unit (p.1, w p.1 + p.2))
      (c.map (q.1, w q.1 + q.2) - normalFrame n c.unit (q.1, w q.1 + q.2)) ≤
      (11/24) * dist ((p.1, w p.1 + p.2) : normalHyperplane n × ℝ) (q.1, w q.1 + q.2) := by
    have h := c.displacement.dist_le_mul _ hpbox _ hqbox
    have hcoe : ((11/24 : ℝ≥0) : ℝ) = 11/24 := by norm_num
    rw [hcoe] at h
    exact h
  have hframe : dist p q ≤ dist (normalFrame n c.unit p) (normalFrame n c.unit q) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      normalFrame_symm_dist_le n c.unit (normalFrame n c.unit p) (normalFrame n c.unit q)
  have hF : ∀ z : normalHyperplane n × ℝ,
      normalFrame n c.unit (z.1, w z.1 + z.2) = normalFrame n c.unit z + w z.1 • n := by
    intro z
    simp only [normalFrame_apply]
    module
  have hnormal : dist (w p.1 • n) (w q.1 • n) ≤ (1/48) * dist p q := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, c.unit, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
    exact hweight
  rw [hF p, hF q] at herror
  have htri : dist (normalFrame n c.unit p) (normalFrame n c.unit q) ≤
      dist (c.map (p.1, w p.1 + p.2)) (c.map (q.1, w q.1 + q.2)) +
      dist (c.map (p.1, w p.1 + p.2) - (normalFrame n c.unit p + w p.1 • n))
        (c.map (q.1, w q.1 + q.2) - (normalFrame n c.unit q + w q.1 • n)) +
      dist (w p.1 • n) (w q.1 • n) := by
    simp only [dist_eq_norm]
    have e : normalFrame n c.unit p - normalFrame n c.unit q =
        (c.map (p.1, w p.1 + p.2) - c.map (q.1, w q.1 + q.2)) -
        ((c.map (p.1, w p.1 + p.2) - (normalFrame n c.unit p + w p.1 • n)) -
          (c.map (q.1, w q.1 + q.2) - (normalFrame n c.unit q + w q.1 • n))) -
        (w p.1 • n - w q.1 • n) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (c.map (p.1, w p.1 + p.2) - c.map (q.1, w q.1 + q.2))
      ((c.map (p.1, w p.1 + p.2) - (normalFrame n c.unit p + w p.1 • n)) -
        (c.map (q.1, w q.1 + q.2) - (normalFrame n c.unit q + w q.1 • n)))
    linarith
  linarith

end NormalOffsetChart

variable {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ}

/-- On the chart box the chart is the normal offset of the chart point. -/
theorem sliceChart_homeo_box (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) {t : ℝ} (ht : |t| ≤ R/128) :
    (sliceChart h y.property).homeo (v.val, t) =
      (chartPoint h y v).val + t • ν (chartPoint h y v).val := by
  have hbox : ((v.val, t) : normalHyperplane (ν y.val) × ℝ) ∈
      closedBall (0 : normalHyperplane (ν y.val)) (7*R/40) ×ˢ Icc (-(R/128)) (R/128) :=
    ⟨v.property, abs_le.mp ht⟩
  exact (sliceChart h y.property).homeo_eq hbox

/-- A normal offset of a chart point is within its size plus `22R/125` of
the chart center. -/
theorem offset_chartPoint_dist_le (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)) (t : ℝ) :
    dist ((chartPoint h y v).val + t • ν (chartPoint h y v).val) y.val ≤ |t| + 22*R/125 := by
  have h1 := chartPoint_dist_center h y v
  rw [Subtype.dist_eq] at h1
  have h2 : dist ((chartPoint h y v).val + t • ν (chartPoint h y v).val) (chartPoint h y v).val =
      |t| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h.unit _ (chartPoint h y v).property,
      mul_one, Real.norm_eq_abs]
  have h3 := dist_triangle ((chartPoint h y v).val + t • ν (chartPoint h y v).val)
    (chartPoint h y v).val y.val
  linarith

/-- **A point where the tent is positive is a chart point.** If the tent at
`y` is positive at the boundary point `x`, then `x` lies over a tangent
vector of length less than `2a` in the chart at `y`. -/
theorem exists_chartPoint_of_sliceTent_pos (h : TwoSidedBalls Y ν R) (y x : Bdry Y) {a : ℝ}
    (ha : 2*a ≤ R/6) (hpos : 0 < sliceTent ν R a y x) :
    ∃ v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40),
      ‖v.val‖ < 2*a ∧ chartPoint h y v = x := by
  have hR := h.pos
  have hν := h.unit y.val y.property
  have hdist := dist_lt_of_sliceTent_pos hpos
  have hproj : ‖horizontalProjection (ν y.val) (x.val - y.val)‖ < 2*a := by
    by_contra hge
    push Not at hge
    have hmin : min (2*a - ‖horizontalProjection (ν y.val) (x.val - y.val)‖)
        (2*a + R/60 - dist x y) ≤ 0 := (min_le_left _ _).trans (by linarith)
    have : sliceTent ν R a y x = 0 := max_eq_left hmin
    linarith
  have hwn : ‖x.val - y.val‖ < 2*a + R/60 := by
    rw [← dist_eq_norm, ← Subtype.dist_eq]
    exact hdist
  let u : normalHyperplane (ν y.val) :=
    ⟨horizontalProjection (ν y.val) (x.val - y.val),
      horizontalProjection_mem _ hν (x.val - y.val)⟩
  have hu : u ∈ closedBall (0 : normalHyperplane (ν y.val)) (7*R/40) := by
    rw [mem_closedBall, dist_zero_right]
    change ‖horizontalProjection (ν y.val) (x.val - y.val)‖ ≤ _
    linarith
  have hheight : 2 * R * |inner ℝ (x.val - y.val) (ν y.val)| ≤ ‖x.val - y.val‖^2 :=
    h.two_mul_inner_le x.property y.property
  have hs : |inner ℝ (ν y.val) (x.val - y.val)| ≤ R/20 := by
    rw [real_inner_comm]
    have hw2 : ‖x.val - y.val‖^2 ≤ (11*R/60)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h1 : 2 * R * |inner ℝ (x.val - y.val) (ν y.val)| ≤ 2 * R * (R/20) := by nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hdecomp : y.val + (u : Ambient d) + inner ℝ (ν y.val) (x.val - y.val) • ν y.val =
      x.val := by
    change y.val + horizontalProjection (ν y.val) (x.val - y.val) +
      inner ℝ (ν y.val) (x.val - y.val) • ν y.val = x.val
    rw [horizontalProjection_apply]
    abel
  have hpatch : TwoSidedBalls.InPatch Y ν R y.val (u : Ambient d)
      (inner ℝ (ν y.val) (x.val - y.val)) := by
    refine ⟨inner_coe_normal u, coe_norm_le hu, hs, ?_⟩
    rw [hdecomp]
    exact x.property
  have huniq : inner ℝ (ν y.val) (x.val - y.val) = sliceHeight h y.property (u : Ambient d) :=
    ((h.exists_localGraph y.property).choose_spec.1 _ (inner_coe_normal u)
      (coe_norm_le hu)).2.2 _ hpatch
  refine ⟨⟨u, hu⟩, hproj, Subtype.ext ?_⟩
  change y.val + (u : Ambient d) + sliceHeight h y.property (u : Ambient d) • ν y.val = x.val
  rw [← huniq]
  exact hdecomp

/-- **Margin of a sheet neighbourhood.** A point within `micro` of the chart
image of a sheet of slope `1/48` over the disc of radius `R/6` is a normal
offset of a chart point, of size at most `R/128` and within `2 micro` of the
sheet height. -/
theorem sheet_margin (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (w : normalHyperplane (ν y.val) → ℝ) {micro : ℝ}
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)))
    (hmicro : 0 < micro) (hsize : R/6 + 2*micro ≤ 7*R/40)
    (hheight : ∀ u ∈ closedBall (0 : normalHyperplane (ν y.val)) (R/6),
      |w u| ≤ R/128 - 2*micro)
    {x : Ambient d}
    (hx : x ∈ thickening micro ((sliceChart h y.property).homeo ''
      graphSheet (closedBall (0 : normalHyperplane (ν y.val)) (R/6)) w)) :
    ∃ v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40), ∃ t : ℝ,
      |t| ≤ R/128 ∧ |t - w v.val| < 2*micro ∧
      x = (chartPoint h y v).val + t • ν (chartPoint h y v).val := by
  obtain ⟨hv, ht, hm⟩ := physicalSheet_inverse_margin_of_slab (sliceChart h y.property).homeo
    (sliceChart h y.property).homeo_symm_lipschitz w
    ((sliceChart h y.property).slabInverseBound w hw) hmicro hsize hheight hx
  refine ⟨⟨((sliceChart h y.property).homeo.symm x).1, hv⟩,
    ((sliceChart h y.property).homeo.symm x).2, ht, hm, ?_⟩
  rw [← sliceChart_homeo_box h y ⟨_, hv⟩ ht]
  exact ((sliceChart h y.property).homeo.apply_symm_apply x).symm

/-- **Support of a graph gate in offset coordinates.** Every support point
of the physical graph gate of two such sheets is a normal offset of size at
most `R/128` of a chart point. -/
theorem graphGate_support_offset (h : TwoSidedBalls Y ν R) (y : Bdry Y)
    (lower upper : normalHyperplane (ν y.val) → ℝ) {micro : ℝ}
    (hl : LipschitzOnWith (1/48 : ℝ≥0) lower
      (closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)))
    (hu : LipschitzOnWith (1/48 : ℝ≥0) upper
      (closedBall (0 : normalHyperplane (ν y.val)) (7*R/40)))
    (hmicro : 0 < micro) (hsize : R/6 + 2*micro ≤ 7*R/40)
    (hlheight : ∀ u ∈ closedBall (0 : normalHyperplane (ν y.val)) (R/6),
      |lower u| ≤ R/128 - 2*micro)
    (huheight : ∀ u ∈ closedBall (0 : normalHyperplane (ν y.val)) (R/6),
      |upper u| ≤ R/128 - 2*micro)
    {x : Ambient d}
    (hx : x ∈ (physicalGraphGate (sliceChart h y.property).homeo
      (closedBall (0 : normalHyperplane (ν y.val)) (R/6)) lower upper micro).support) :
    ∃ v : closedBall (0 : normalHyperplane (ν y.val)) (7*R/40), ∃ t : ℝ,
      |t| ≤ R/128 ∧ x = (chartPoint h y v).val + t • ν (chartPoint h y v).val := by
  have hR := h.pos
  rcases hx with (hband | hlow) | hup
  · obtain ⟨z, hz, rfl⟩ := hband
    have hz1 : z.1 ∈ closedBall (0 : normalHyperplane (ν y.val)) (7*R/40) :=
      closedBall_subset_closedBall (by linarith) hz.1
    have hlo := (abs_le.mp (hlheight z.1 hz.1)).1
    have hhi := (abs_le.mp (huheight z.1 hz.1)).2
    have ht : |z.2| ≤ R/128 := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨⟨z.1, hz1⟩, z.2, ht, sliceChart_homeo_box h y ⟨z.1, hz1⟩ ht⟩
  · obtain ⟨v, t, ht, _, hxe⟩ := sheet_margin h y lower hl hmicro hsize hlheight hlow
    exact ⟨v, t, ht, hxe⟩
  · obtain ⟨v, t, ht, _, hxe⟩ := sheet_margin h y upper hu hmicro hsize huheight hup
    exact ⟨v, t, ht, hxe⟩

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.NormalOffsetChart.homeo_symm_lipschitz,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.NormalOffsetChart.slabInverseBound,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_chartPoint_of_sliceTent_pos,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sheet_margin,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.graphGate_support_offset] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
