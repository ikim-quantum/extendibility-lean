import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Lean.Util.CollectAxioms

/-!
# Thickening a compact set through its frontier

Outside the interior of a compact set, a nearest point can be chosen on the
frontier. Consequently a positive metric thickening consists exactly of the
original interior and a thickening of the frontier. The empty set is allowed,
and no reach, smoothness, or finite-dimensionality assumption is used.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {x : E} {a b : ℝ}

/-- A nearest point outside the interior may be chosen on the actual frontier. -/
theorem exists_frontier_nearest (hK : IsCompact K) (hne : K.Nonempty)
    (hx : x ∉ interior K) :
    ∃ p ∈ frontier K, infDist x K = dist x p := by
  by_cases hxK : x ∈ K
  · refine ⟨x, ?_, by simp [infDist_zero_of_mem hxK]⟩
    rw [hK.isClosed.frontier_eq]
    exact ⟨hxK, hx⟩
  obtain ⟨p, hp, hd⟩ := hK.exists_infDist_eq_dist hne x
  refine ⟨p, ?_, hd⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp, ?_⟩
  apply closedBall_infDist_compl_subset_closure (s := Kᶜ) hxK
  simpa only [compl_compl, mem_closedBall, dist_comm] using hd.ge

/-- This equality also includes the empty set, whose `infDist` is zero. -/
theorem infDist_frontier_eq_of_not_mem_interior (hK : IsCompact K)
    (hx : x ∉ interior K) : infDist x (frontier K) = infDist x K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p, hp, hd⟩ := exists_frontier_nearest hK hne hx
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hp).trans_eq hd.symm
  · exact infDist_le_infDist_of_subset
      (frontier_subset_closure.trans hK.isClosed.closure_subset) ⟨p, hp⟩

/-- Thickening the entire compact set adds precisely its interior to the
thickened frontier. -/
theorem thickening_eq_interior_union_frontier (hK : IsCompact K) (ha : 0 < a) :
    thickening a K = interior K ∪ thickening a (frontier K) := by
  ext x
  constructor
  · intro hx
    by_cases hi : x ∈ interior K
    · exact Or.inl hi
    obtain ⟨q, hq, hxq⟩ := mem_thickening_iff.mp hx
    obtain ⟨p, hp, hd⟩ := exists_frontier_nearest hK ⟨q, hq⟩ hi
    exact Or.inr (mem_thickening_iff.mpr
      ⟨p, hp, hd.symm.trans_le (infDist_le_dist_of_mem hq) |>.trans_lt hxq⟩)
  · rintro (hx | hx)
    · exact self_subset_thickening ha K (interior_subset hx)
    · exact thickening_subset_of_subset a
        (frontier_subset_closure.trans hK.isClosed.closure_subset) hx

/-- Successive positive metric buffers add their radii in a real normed space. -/
theorem thickening_thickening_eq_add (K : Set E) (ha : 0 < a) (hb : 0 < b) :
    thickening b (thickening a K) = thickening (a + b) K := by
  simpa only [add_comm] using thickening_thickening hb ha K

/-- Closing the thickening gives the full closed metric buffer. -/
theorem closure_thickening_eq_cthickening (K : Set E) (ha : 0 < a) :
    closure (thickening a K) = cthickening a K :=
  closure_thickening ha K

open Lean Elab Command in
run_cmd do
  for decl in #[``exists_frontier_nearest,
      ``infDist_frontier_eq_of_not_mem_interior,
      ``thickening_eq_interior_union_frontier,
      ``thickening_thickening_eq_add,
      ``closure_thickening_eq_cthickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
