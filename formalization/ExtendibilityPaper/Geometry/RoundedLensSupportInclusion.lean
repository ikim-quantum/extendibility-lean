import ExtendibilityPaper.Geometry.SmoothedRoundedLensComparison
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Exact exterior localization of the rounded replacement

A point outside an open region can reach its frontier no farther away than
any point in its closure. Applying this to the actual raw lens converts the
proved filled-lens approximation into an original-sheet support inclusion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.Geometry

section FrontierDistance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first boundary met on the way into a region is no farther than any
point in its closure. Finite-dimensional nearest-point existence gives the
same statement without selecting a parametrized first-exit time. -/
theorem exists_frontier_dist_le_of_not_mem {U : Set E} {p q : E}
    (hp : p∉U) (hq : q∈closure U) : ∃z∈frontier U, dist p z≤dist p q := by
  have hU : U.Nonempty := closure_nonempty_iff.mp ⟨q,hq⟩
  have hne : Uᶜ≠univ := by
    intro he
    obtain ⟨u,hu⟩ := hU
    have huc : u∈Uᶜ := by rw [he]; exact mem_univ _
    exact huc hu
  obtain ⟨z,hz,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist (s:=Uᶜ) hp hne
  rw [frontier_compl] at hz
  rw [compl_compl] at hd
  refine ⟨z,hz,?_⟩
  rw [← hd,← infDist_closure]
  exact infDist_le_dist_of_mem hq

/-- A closed-error approximation to the filled raw body controls every
exterior point by the same distance to the actual raw boundary. -/
theorem exterior_near_frontier_of_near_closure {K U : Set E} {ε : ℝ}
    (hnear : ∀q∈K, ∃z∈closure U, dist q z≤ε) {p:E} (hp:p∈K) (hU:p∉U) :
    ∃z∈frontier U, dist p z≤ε := by
  obtain ⟨q,hq,hd⟩ := hnear p hp
  obtain ⟨z,hz,hzd⟩ := exists_frontier_dist_le_of_not_mem hU hq
  exact ⟨z,hz,hzd.trans hd⟩

/-- Full support localization: the new filled region and a neighborhood of
any of its patches stay in the old interior or the old boundary neighborhood.
No interior-inclusion or stability hypothesis is assumed. -/
theorem support_subset_interior_union_thickening_frontier {K U L : Set E} {ε a : ℝ}
    (ha : 0<a) (hLK : L⊆K) (hnear : ∀q∈K, ∃z∈closure U, dist q z≤ε) :
    K ∪ thickening a L ⊆ U ∪ thickening (a+ε) (frontier U) := by
  intro p hp
  by_cases hU : p∈U
  · exact Or.inl hU
  right
  rcases hp with hp | hp
  · obtain ⟨z,hz,hd⟩ := exterior_near_frontier_of_near_closure hnear hp hU
    exact mem_thickening_iff.mpr ⟨z,hz,by linarith⟩
  · obtain ⟨q,hq,hdpq⟩ := mem_thickening_iff.mp hp
    obtain ⟨v,hv,hdqv⟩ := hnear q (hLK hq)
    obtain ⟨z,hz,hdpz⟩ := exists_frontier_dist_le_of_not_mem hU hv
    refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
    have htri := dist_triangle p q v
    linarith

end FrontierDistance
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.exists_frontier_dist_le_of_not_mem,
      ``ExtendibilityPaper.Geometry.exterior_near_frontier_of_near_closure,
      ``ExtendibilityPaper.Geometry.support_subset_interior_union_thickening_frontier] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
