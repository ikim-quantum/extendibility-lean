import ExtendibilityPaper.Geometry.WorkingCollarCircuit

/-!
# Queries disjoint from all actual gate supports

A gate may discard points, but cannot create a new point outside its
support. Therefore every surviving output query disjoint from all supports
was already contained in the input. This statement uses actual disjointness;
equality of a backwards cone with its query would not suffice.
-/

namespace ExtendibilityPaper.Geometry
open Set

variable {X : Type*}

namespace Gate

/-- An output point in a set disjoint from the gate support must preexist. -/
theorem Transforms.inactive_inter_subset {g : Gate X} {initial target S : Set X}
    (h : g.Transforms initial target) (hS : Disjoint S g.support) :
    S ∩ target ⊆ initial := by
  intro x hx
  exact (h.2.2 ⟨hx.2,fun hg => Set.disjoint_left.mp hS hx.1 hg⟩).1

end Gate

namespace Layer

/-- The no-new-points condition propagates an inactive query backwards
through one parallel layer. -/
theorem Transforms.inactive_inter_subset {L : Layer X} {initial target S : Set X}
    (h : L.Transforms initial target)
    (hS : ∀ j, Disjoint S (L.gate j).support) :
    S ∩ target ⊆ initial :=
  Gate.Transforms.inactive_inter_subset h (disjoint_combined_support hS)

end Layer

namespace Circuit

/-- A query disjoint from every actual gate support has no new surviving
output points, even though the run may discard points. -/
theorem Transforms.inactive_inter_subset
    {C : Circuit X} {initial target S : Set X}
    (h : C.Transforms initial target)
    (hS : ∀ L ∈ C, ∀ j, Disjoint S (L.gate j).support) :
    S ∩ target ⊆ initial := by
  induction h with
  | nil Y => exact Set.inter_subset_right
  | @cons L C Y Z W step tail ih =>
    intro x hx
    have hxZ := ih (fun K hK => hS K (List.mem_cons_of_mem L hK)) hx
    exact step.inactive_inter_subset (hS L List.mem_cons_self) ⟨hx.1,hxZ⟩

/-- An inactive query contained in the target lies entirely in the input. -/
theorem Transforms.inactive_query_subset_initial
    {C : Circuit X} {initial target S : Set X}
    (h : C.Transforms initial target) (hStarget : S ⊆ target)
    (hS : ∀ L ∈ C, ∀ j, Disjoint S (L.gate j).support) :
    S ⊆ initial := by
  intro x hx
  exact h.inactive_inter_subset hS ⟨hx,hStarget hx⟩

end Circuit

namespace WorkingCollar

open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Every nonpositive cut lies in any positive-width strict witness region. -/
theorem cutRegion_subset_witnessRegion_of_nonpos
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b)
    {s w : ℝ} (hs : s ≤ 0) (hw : 0 < w) :
    cutRegion u a b s ⊆ witnessRegion f.boundary a w :=
  (cutRegion_mono u a b hs).trans
    (cutRegion_subset_witnessRegion u a b hb (s := 0) le_rfl hw)

/-- For an actual completed-collar run, an inactive output query is
contained in the input cut and hence in the strict initial witness. -/
theorem inactive_query_subset_input_cut_and_witnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b)
    {s t w : ℝ} (hs : s ≤ 0) (hw : 0 < w)
    {C : Circuit (Completion f.boundary a)} {S : Set (Completion f.boundary a)}
    (hrun : C.Transforms (cutRegion u a b s) (cutRegion u a b t))
    (hStarget : S ⊆ cutRegion u a b t)
    (hS : ∀ L ∈ C, ∀ j, Disjoint S (L.gate j).support) :
    S ⊆ cutRegion u a b s ∧ S ⊆ witnessRegion f.boundary a w := by
  have hin := hrun.inactive_query_subset_initial hStarget hS
  exact ⟨hin,hin.trans (cutRegion_subset_witnessRegion_of_nonpos u a b hb hs hw)⟩

/-- The buffered macro cutoffs retain every inactive target query inside
the original strict witness of width `2*r`. -/
theorem inactive_macro_query_subset_witnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b)
    {r : ℝ} (hr : 0 < r)
    {C : Circuit (Completion f.boundary a)} {S : Set (Completion f.boundary a)}
    (hrun : C.Transforms (cutRegion u a b (-2*r)) (cutRegion u a b (3*r)))
    (hStarget : S ⊆ cutRegion u a b (3*r))
    (hS : ∀ L ∈ C, ∀ j, Disjoint S (L.gate j).support) :
    S ⊆ cutRegion u a b (-2*r) ∧ S ⊆ witnessRegion f.boundary a (2*r) :=
  inactive_query_subset_input_cut_and_witnessRegion u a b hb
    (by linarith) (by positivity) hrun hStarget hS

end WorkingCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.Gate.Transforms.inactive_inter_subset,
      ``ExtendibilityPaper.Geometry.Layer.Transforms.inactive_inter_subset,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.inactive_inter_subset,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.inactive_query_subset_initial,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cutRegion_subset_witnessRegion_of_nonpos,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inactive_query_subset_input_cut_and_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inactive_macro_query_subset_witnessRegion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
