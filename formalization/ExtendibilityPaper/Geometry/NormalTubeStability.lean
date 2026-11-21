import ExtendibilityPaper.Geometry.NormalTubeChartStability
import ExtendibilityPaper.Geometry.NormalTubeShortChord

/-! Global embedded tubes from quantitative graph perturbations.
Local graph and normal estimates prove injectivity in a chart. Uniform
position control and the old short-chord cover put every possible global
collision in one of these charts. This is a sufficient stability criterion;
constructing a smoothing with these estimates remains a separate task. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry

variable {N E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit graph, normal and separation estimates preserve a global
normal tube. All local normal-tube injection is derived from the displayed
estimates, rather than supplied as an extra premise. -/
theorem normalTube_injOn_of_quantitative_graph_charts (F₀ F₁ n : N → E)
    {ε h δ α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hclose : ∀ x,dist (F₁ x) (F₀ x) ≤ ε) (hn : ∀ x,‖n x‖ ≤ 1)
    (hscale : 2*ε+2*h < δ) (hsmall : α+h*L+β < 1)
    {ι : Type*} (n₀ : ι → E) (hn₀ : ∀ i,‖n₀ i‖ = 1)
    (chart : ∀ i,normalHyperplane (n₀ i) → N)
    (domain : ∀ i,Set (normalHyperplane (n₀ i)))
    (hcover : ∀ x y,dist (F₀ x) (F₀ y) < δ →
      ∃ i v w,v ∈ domain i ∧ w ∈ domain i ∧ chart i v=x ∧ chart i w=y)
    (hres : ∀ i,∀ v ∈ domain i,∀ w ∈ domain i,
      ‖(F₁ (chart i v)-(v:E))-(F₁ (chart i w)-(w:E))‖ ≤ α*‖v-w‖)
    (hcap : ∀ i,∀ v ∈ domain i,‖n (chart i v)-n₀ i‖ ≤ β)
    (hLip : ∀ i,∀ v ∈ domain i,∀ w ∈ domain i,
      ‖n (chart i v)-n (chart i w)‖ ≤ L*‖v-w‖) :
    InjOn (fun p : N × ℝ => F₁ p.1 + p.2 • n p.1) (univ ×ˢ Icc (-h) h) := by
  apply normalTube_injOn_of_short_chord_charts F₀ F₁ n hclose hn hscale chart domain hcover
  intro i
  exact normalTube_chart_injOn (G:=F₁ ∘ chart i) (n:=n ∘ chart i)
    (hn₀ i) hα hβ hL hh (hres i) (hcap i) (hLip i) hsmall

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.normalTube_injOn_of_quantitative_graph_charts do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in quantitative tube stability"
