import ExtendibilityPaper.Geometry.TameGrowthNormalFrame

/-!
# Quantitative stability of normal coordinates on a graph chart

A small Lipschitz residual from a flat graph, together with a nearly constant
Lipschitz normal field, gives an explicit lower bound for the offset map on a
closed height strip. No injectivity of the offset map is assumed.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n₀ : E} (hn₀ : ‖n₀‖ = 1)
variable {Ω : Set (normalHyperplane n₀)} {G n : normalHyperplane n₀ → E}
variable {α β L h : ℝ}

/-- The offset map differs from the flat normal frame by a controlled
Lipschitz residual in the maximum product norm. -/
theorem normalTube_chart_residual_bound
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hres : ∀ v ∈ Ω, ∀ w ∈ Ω,
      ‖(G v - (v : E)) - (G w - (w : E))‖ ≤ α * ‖v - w‖)
    (hN : ∀ v ∈ Ω, ‖n v - n₀‖ ≤ β)
    (hLip : ∀ v ∈ Ω, ∀ w ∈ Ω, ‖n v - n w‖ ≤ L * ‖v - w‖)
    {p q : normalHyperplane n₀ × ℝ}
    (hp : p ∈ Ω ×ˢ Set.Icc (-h) h) (hq : q ∈ Ω ×ˢ Set.Icc (-h) h) :
    ‖((G p.1 + p.2 • n p.1) - normalFrame n₀ hn₀ p) -
      ((G q.1 + q.2 • n q.1) - normalFrame n₀ hn₀ q)‖ ≤
        (α + h * L + β) * ‖p - q‖ := by
  have heq : ((G p.1 + p.2 • n p.1) - normalFrame n₀ hn₀ p) -
      ((G q.1 + q.2 • n q.1) - normalFrame n₀ hn₀ q) =
      ((G p.1 - (p.1 : E)) - (G q.1 - (q.1 : E))) +
        p.2 • (n p.1 - n q.1) + (p.2 - q.2) • (n q.1 - n₀) := by
    simp only [normalFrame_apply]
    module
  have ht : |p.2| ≤ h := abs_le.mpr hp.2
  have hf : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hs : |p.2 - q.2| ≤ ‖p - q‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
  have hn1 : ‖p.2 • (n p.1 - n q.1)‖ ≤ h * (L * ‖p.1 - q.1‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ht (hLip _ hp.1 _ hq.1) (norm_nonneg _) hh
  have hn2 : ‖(p.2 - q.2) • (n q.1 - n₀)‖ ≤ |p.2 - q.2| * β := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hN _ hq.1) (abs_nonneg _)
  rw [heq]
  calc
    _ ≤ ‖(G p.1 - (p.1 : E)) - (G q.1 - (q.1 : E))‖ +
        ‖p.2 • (n p.1 - n q.1)‖ + ‖(p.2 - q.2) • (n q.1 - n₀)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ α * ‖p.1 - q.1‖ + h * (L * ‖p.1 - q.1‖) + |p.2 - q.2| * β :=
      add_le_add (add_le_add (hres _ hp.1 _ hq.1) hn1) hn2
    _ ≤ (α + h * L + β) * ‖p - q‖ := by
      have ha := mul_le_mul_of_nonneg_left hf hα
      have hl := mul_le_mul_of_nonneg_left hf (mul_nonneg hh hL)
      have hb := mul_le_mul_of_nonneg_right hs hβ
      nlinarith

include hn₀ in
/-- Explicit lower metric bound for an offset chart close to a flat normal
frame. The coefficient need not be positive for this inequality. -/
theorem normalTube_chart_lower_bound
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hres : ∀ v ∈ Ω, ∀ w ∈ Ω,
      ‖(G v - (v : E)) - (G w - (w : E))‖ ≤ α * ‖v - w‖)
    (hN : ∀ v ∈ Ω, ‖n v - n₀‖ ≤ β)
    (hLip : ∀ v ∈ Ω, ∀ w ∈ Ω, ‖n v - n w‖ ≤ L * ‖v - w‖)
    {p q : normalHyperplane n₀ × ℝ}
    (hp : p ∈ Ω ×ˢ Set.Icc (-h) h) (hq : q ∈ Ω ×ˢ Set.Icc (-h) h) :
    (1 - (α + h * L + β)) * ‖p - q‖ ≤
      ‖(G p.1 + p.2 • n p.1) - (G q.1 + q.2 • n q.1)‖ := by
  have hflat : ‖p - q‖ ≤ ‖normalFrame n₀ hn₀ (p - q)‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      normalFrame_symm_norm_le n₀ hn₀ (normalFrame n₀ hn₀ (p - q))
  have heq : normalFrame n₀ hn₀ (p - q) =
      ((G p.1 + p.2 • n p.1) - (G q.1 + q.2 • n q.1)) -
        (((G p.1 + p.2 • n p.1) - normalFrame n₀ hn₀ p) -
          ((G q.1 + q.2 • n q.1) - normalFrame n₀ hn₀ q)) := by
    rw [map_sub]
    abel
  have hb := normalTube_chart_residual_bound hn₀ hα hβ hL hh hres hN hLip hp hq
  rw [heq] at hflat
  have ht := hflat.trans (norm_sub_le _ _)
  linarith

include hn₀ in
/-- A graph chart with residual constant below one has injective normal
coordinates throughout the specified closed height strip. -/
theorem normalTube_chart_injOn
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hres : ∀ v ∈ Ω, ∀ w ∈ Ω,
      ‖(G v - (v : E)) - (G w - (w : E))‖ ≤ α * ‖v - w‖)
    (hN : ∀ v ∈ Ω, ‖n v - n₀‖ ≤ β)
    (hLip : ∀ v ∈ Ω, ∀ w ∈ Ω, ‖n v - n w‖ ≤ L * ‖v - w‖)
    (hsmall : α + h * L + β < 1) :
    Set.InjOn (fun p : normalHyperplane n₀ × ℝ => G p.1 + p.2 • n p.1)
      (Ω ×ˢ Set.Icc (-h) h) := by
  intro p hp q hq heq
  change G p.1 + p.2 • n p.1 = G q.1 + q.2 • n q.1 at heq
  have hb := normalTube_chart_lower_bound hn₀ hα hβ hL hh hres hN hLip hp hq
  rw [heq, sub_self, norm_zero] at hb
  have hz : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalTube_chart_residual_bound,
      ``ExtendibilityPaper.Geometry.normalTube_chart_lower_bound,
      ``ExtendibilityPaper.Geometry.normalTube_chart_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
