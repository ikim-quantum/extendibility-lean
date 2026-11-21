import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Metric margins between complements of neighborhoods

A closed buffer of radius `δ` around points outside the open `b`-neighborhood
of `S` remains outside its open `w`-neighborhood when `w + δ ≤ b`. Compactness
of the buffered set supplies an actual nearby point, including at the closed
buffer's boundary. The empty-set case is included by the closed-ball union
formula; no reach, manifold, or selected nearest-point hypothesis is needed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.NeighborhoodComplement

variable {E : Type*} [PseudoMetricSpace E]
  {A S : Set E} {x y : E} {w b δ : ℝ}

/-- Moving by at most the available margin cannot enter the smaller open
neighborhood. No positivity hypothesis is needed for this pointwise form. -/
theorem not_mem_thickening_of_dist_le
    (hx : x ∉ thickening b S) (hxy : dist y x ≤ δ) (hmargin : w + δ ≤ b) :
    y ∉ thickening w S := by
  intro hy
  obtain ⟨q, hq, hyq⟩ := mem_thickening_iff.mp hy
  apply hx
  apply mem_thickening_iff.mpr
  refine ⟨q, hq, ?_⟩
  have htriangle := dist_triangle x y q
  rw [dist_comm x y] at htriangle
  linarith

/-- A whole closed ball fits in the complement of the smaller neighborhood. -/
theorem closedBall_subset_compl_thickening
    (hx : x ∉ thickening b S) (hmargin : w + δ ≤ b) :
    closedBall x δ ⊆ (thickening w S)ᶜ := by
  intro y hy
  exact not_mem_thickening_of_dist_le hx (mem_closedBall.mp hy) hmargin

/-- The closed metric buffer of an actual compact readout fits into the
smaller neighborhood complement. The readout and forbidden set may be empty. -/
theorem cthickening_subset_compl_thickening (hA : IsCompact A)
    (havoid : A ⊆ (thickening b S)ᶜ) (hδ : 0 ≤ δ) (hmargin : w + δ ≤ b) :
    cthickening δ A ⊆ (thickening w S)ᶜ := by
  rw [hA.cthickening_eq_biUnion_closedBall hδ]
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
  exact closedBall_subset_compl_thickening (havoid hx) hmargin hy

/-- The corresponding disjointness statement preserves strict exclusion
from the open forbidden neighborhood even at the closed buffer boundary. -/
theorem disjoint_cthickening_thickening (hA : IsCompact A)
    (havoid : A ⊆ (thickening b S)ᶜ) (hδ : 0 ≤ δ) (hmargin : w + δ ≤ b) :
    Disjoint (cthickening δ A) (thickening w S) := by
  apply disjoint_left.mpr
  intro y hy hyS
  exact cthickening_subset_compl_thickening hA havoid hδ hmargin hy hyS

/-- The manuscript's half-thickness readout has a closed `2r₁` buffer
avoiding the quarter-thickness patch neighborhood whenever `8r₁ ≤ a`. -/
theorem cthickening_two_mul_subset_compl_quarter {a r₁ : ℝ}
    (hA : IsCompact A) (havoid : A ⊆ (thickening (a / 2) S)ᶜ)
    (hr₁ : 0 ≤ r₁) (hscale : 8 * r₁ ≤ a) :
    cthickening (2 * r₁) A ⊆ (thickening (a / 4) S)ᶜ := by
  apply cthickening_subset_compl_thickening hA havoid
  · positivity
  · linarith

open Lean Elab Command in
run_cmd do
  for decl in #[``not_mem_thickening_of_dist_le,
      ``closedBall_subset_compl_thickening,
      ``cthickening_subset_compl_thickening,
      ``disjoint_cthickening_thickening,
      ``cthickening_two_mul_subset_compl_quarter] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.NeighborhoodComplement
