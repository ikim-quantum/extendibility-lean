import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
# Actual boundaries of regular scalar sublevels

A nonzero derivative on a scalar level excludes a local extremum there.
Consequently the interiors and frontiers of the literal closed sublevel
and superlevel are determined by strict inequality and equality. These
statements require no level-manifold or boundary-identification premise.
-/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {a : ℝ}

theorem interior_closedSublevel (hf : Continuous f)
    (hreg : ∀ x, f x = a → fderiv ℝ f x ≠ 0) :
    interior {x | f x ≤ a} = {x | f x < a} := by
  apply Subset.antisymm
  · intro x hx
    have hle : f x ≤ a := show x ∈ {x | f x ≤ a} from interior_subset hx
    apply lt_of_le_of_ne hle
    intro heq
    have hmax : IsLocalMax f x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact (show f y ≤ a from hy).trans_eq heq.symm
    exact hreg x heq hmax.fderiv_eq_zero
  · exact interior_maximal (fun x hx => show f x ≤ a from (show f x < a from hx).le)
      (isOpen_lt hf continuous_const)

theorem interior_closedSuperlevel (hf : Continuous f)
    (hreg : ∀ x, f x = a → fderiv ℝ f x ≠ 0) :
    interior {x | a ≤ f x} = {x | a < f x} := by
  apply Subset.antisymm
  · intro x hx
    have hle : a ≤ f x := show x ∈ {x | a ≤ f x} from interior_subset hx
    apply lt_of_le_of_ne hle
    intro heq
    have hmin : IsLocalMin f x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact heq.symm.trans_le (show a ≤ f y from hy)
    exact hreg x heq.symm hmin.fderiv_eq_zero
  · exact interior_maximal (fun x hx => show a ≤ f x from (show a < f x from hx).le)
      (isOpen_lt continuous_const hf)

theorem frontier_closedSublevel (hf : Continuous f)
    (hreg : ∀ x, f x = a → fderiv ℝ f x ≠ 0) :
    frontier {x | f x ≤ a} = {x | f x = a} := by
  rw [frontier, (isClosed_le hf continuous_const).closure_eq,
    interior_closedSublevel hf hreg]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact le_antisymm_iff.symm

theorem frontier_closedSuperlevel (hf : Continuous f)
    (hreg : ∀ x, f x = a → fderiv ℝ f x ≠ 0) :
    frontier {x | a ≤ f x} = {x | f x = a} := by
  rw [frontier, (isClosed_le continuous_const hf).closure_eq,
    interior_closedSuperlevel hf hreg]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.interior_closedSublevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.interior_closedSuperlevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.frontier_closedSublevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.frontier_closedSuperlevel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
