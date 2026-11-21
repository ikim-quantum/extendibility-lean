import ExtendibilityPaper.SectionNine.MergingInnerAttachRegular

/-!
# Inputs for the tiny starting level of the attaching disk

In the chart `attachingChart`, the excess `G = dist(chart v, rim)² - (b/2)²` is bounded on
both sides by the squared rim distance of the foot:

  `(1 - b/(2s)) δ(v)² ≤ G(v) ≤ (1 + b/(2s)) δ(v)²`.

Hence `G` is nonnegative, vanishes exactly at the chart points whose foot is on the rim,
and is positive exactly where the foot is off the rim. These are the value statements
`G(θ,0) = 0` and the two-sided quadratic bound needed for the Taylor argument at the rim.

**This module does not contain the starting disk.** The radial derivative estimate near
the rim, the radial graph of a small level and its identification with a planar disk are
not proved here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The excess of the squared raised rim distance over `(b/2)²`, in the chart. -/
def raisedExcess (j : Bool) (b : ℝ) (v : normalHyperplane (capAxis i j)) : ℝ :=
  raisedRimDistanceSq F i ν hs tube j b v - (b/2)^2

/-- The distance of the foot of a chart point to the physical rim. -/
def footRimDistance (j : Bool) (v : normalHyperplane (capAxis i j)) : ℝ :=
  infDist (F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v))
    (F.boundaryMap '' rim i j)

theorem footRimDistance_nonneg (j : Bool) (v : normalHyperplane (capAxis i j)) :
    0 ≤ footRimDistance F i j v := infDist_nonneg

theorem continuous_raisedExcess (j : Bool) (b : ℝ) :
    Continuous (raisedExcess F i ν hs tube j b) :=
  ((((continuous_infDist_pt _).comp (contDiff_attachingChart F i ν hs tube j b).continuous).pow 2)).sub
    continuous_const

/-- **Two-sided quadratic bound.** -/
theorem raisedExcess_bounds (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (v : normalHyperplane (capAxis i j)) :
    (1 - b/2/s) * footRimDistance F i j v ^ 2 ≤ raisedExcess F i ν hs tube j b v ∧
      raisedExcess F i ν hs tube j b v ≤ (1 + b/2/s) * footRimDistance F i j v ^ 2 := by
  have h1 := le_raised_rim_distance F i ν hs tube hd j hb hbs
    (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v)
  have h2 := raised_rim_distance_le F i ν hs tube hd j hb hbs
    (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v)
  unfold raisedExcess raisedRimDistanceSq footRimDistance
  rw [attachingChart_eq_outer]
  constructor <;> linarith

private theorem factor_pos {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) (hs : 0 < s) :
    (7/8 : ℝ) ≤ 1 - b/2/s := by
  have : b/2/s ≤ 1/8 := by rw [div_le_iff₀ hs]; linarith
  linarith

theorem raisedExcess_nonneg (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (v : normalHyperplane (capAxis i j)) : 0 ≤ raisedExcess F i ν hs tube j b v := by
  have h := (raisedExcess_bounds F i ν hs tube hd j hb hbs v).1
  have hf := factor_pos hb hbs hs
  nlinarith [sq_nonneg (footRimDistance F i j v)]

/-- The excess vanishes at chart points whose foot lies on the rim. -/
theorem raisedExcess_eq_zero_of_foot_mem_rim (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) {v : normalHyperplane (capAxis i j)}
    (hv : inverseStereoSphere (capAxis i j) (capAxis_norm i j) v ∈ rim i j) :
    raisedExcess F i ν hs tube j b v = 0 := by
  have hfoot : footRimDistance F i j v = 0 := infDist_zero_of_mem ⟨_, hv, rfl⟩
  have h := raisedExcess_bounds F i ν hs tube hd j hb hbs v
  rw [hfoot] at h
  have h0 := raisedExcess_nonneg F i ν hs tube hd j hb hbs v
  linarith [h.2]

/-- The excess is positive exactly where the foot is off the rim. -/
theorem raisedExcess_pos_iff (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (v : normalHyperplane (capAxis i j)) :
    0 < raisedExcess F i ν hs tube j b v ↔ 0 < footRimDistance F i j v := by
  have h := raisedExcess_bounds F i ν hs tube hd j hb hbs v
  have hf := factor_pos hb hbs hs
  have hδ := footRimDistance_nonneg F i j v
  constructor
  · intro hpos
    by_contra hnot
    have hz : footRimDistance F i j v = 0 := le_antisymm (not_lt.mp hnot) hδ
    rw [hz] at h
    linarith [h.2]
  · intro hpos
    have hsq : 0 < footRimDistance F i j v ^ 2 := pow_pos hpos 2
    nlinarith [h.1]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_bounds,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_nonneg,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_eq_zero_of_foot_mem_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_pos_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_bounds
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raisedExcess_pos_iff
