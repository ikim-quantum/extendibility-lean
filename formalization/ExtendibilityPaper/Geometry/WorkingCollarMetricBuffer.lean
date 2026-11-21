import ExtendibilityPaper.Geometry.WorkingCollar
import Mathlib.Topology.MetricSpace.Thickening
import Lean.Util.CollectAxioms

/-! Every point of the actual attached source has physical distance at
most its collar width from an original source occurrence. -/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- This bound uses the literal unit normal formula on the attached strip;
neither an injective physical immersion nor a reach assumption is needed. -/
theorem extendedMap_range_subset_cthickening (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {a : ℝ} (_ha : 0 ≤ a) :
    range (extendedMap f normal a) ⊆ cthickening a (range f.map) := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨w,rfl⟩ := cover_surjective f.boundary a z
  cases w with
  | inl x =>
      simp only [cover,Sum.elim_inl,extendedMap_original]
      exact self_subset_cthickening _ ⟨x,rfl⟩
  | inr p =>
      simp only [cover,Sum.elim_inr,extendedMap_outer]
      apply mem_cthickening_of_dist_le _ (f.boundaryMap p.1) a (range f.map)
        ⟨f.boundary.inclusion p.1,rfl⟩
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,
        normal.norm_one,mul_one,Real.norm_eq_abs,abs_of_nonpos p.2.property.2]
      linarith [p.2.property.1]

/-- Physical buffers protect the whole actual completion, including its
outer endpoint, for any genuine unit normal of the moving immersion. -/
theorem extendedMap_range_disjoint_of_cthickening
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) {a : ℝ} (ha : 0 ≤ a)
    {K H : Set (Ambient d)} (hK : range f.map ⊆ K)
    (hdis : Disjoint (cthickening a K) H) :
    Disjoint (range (extendedMap f normal a)) H :=
  hdis.mono_left ((extendedMap_range_subset_cthickening f normal ha).trans
    (cthickening_subset_of_subset a hK))

open Lean Elab Command in
run_cmd do
  for decl in #[``extendedMap_range_subset_cthickening,
      ``extendedMap_range_disjoint_of_cthickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.WorkingCollar
