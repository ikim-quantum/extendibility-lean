import ExtendibilityPaper.Geometry.WorkingCollarCommonAnchor
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition

/-! Actual simultaneous source transitions on one neighborhood of a tame
region. The embeddings, their physical equations, and the triangle law are
all constructed from the geometry, before any quantum data is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem exists_open_transition_family (p : Point b R) (r : ℝ)
    (hr : 0 < r) (hR : 8*r < R) :
    ∃ (O : Set (Point b R)), IsOpen O ∧ p ∈ O ∧
      ∃ (T : O → O → Completion b (3*r) → Completion b (4*r))
        (I : O → O → Completion b r → Completion b (3*r)),
      Continuous (fun qsx : (O × O) × Completion b (3*r) => T qsx.1.1 qsx.1.2 qsx.2) ∧
      Continuous (fun qsx : (O × O) × Completion b r => I qsx.1.1 qsx.1.2 qsx.2) ∧
      (∀ q s, IsClosedEmbedding (T q s)) ∧
      (∀ (q s : O) x, q.val.completedMap (4*r) (T q s x) = s.val.completedMap (3*r) x) ∧
      (∀ q x, T q q x = inclusion (by linarith : 3*r ≤ 4*r) x) ∧
      (∀ q s x, |(T q s x).val.2-x.val.2| < r/2) ∧
      (∀ q s x, inclusion (by linarith : 3*r ≤ 4*r) (I q s x) =
        T q s (inclusion (by linarith : r ≤ 3*r) x)) ∧
      (∀ q s t x, T q s (I s t x) = T q t (inclusion (by linarith : r ≤ 3*r) x)) ∧
      (∀ q s, T q s '' witnessRegion b (3*r) (2*r) ⊆ witnessRegion b (4*r) (3*r)) ∧
      (∀ q s, T q s '' visibleRegion b (3*r) ⊆ witnessRegion b (4*r) r) := by
  obtain ⟨O,hO,hp,E,hE,hemb,hphysical,_,hcover,hheight⟩ :=
    p.exists_open_common_anchor r hr hR
  let F : O → Completion b (4*r) → Completion b (8*r) := fun q x => E (q,x)
  have hinj (q : O) : Function.Injective (F q) := (hemb q).injective
  refine ⟨O,hO,hp,anchoredTransition F hr hcover hheight,
    anchoredTransitionInner F hr hcover hheight,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact continuous_anchoredTransition F hr hcover hheight hE hinj
  · exact continuous_anchoredTransitionInner F hr hcover hheight hE hinj
  · exact anchoredTransition_isClosedEmbedding F hr hcover hheight hE hinj
  · exact anchoredTransition_physical F hr hcover hheight p Subtype.val hphysical
  · exact anchoredTransition_diagonal F hr hcover hheight hinj
  · exact anchoredTransition_height F hr hcover hheight
  · exact inclusion_anchoredTransitionInner F hr hcover hheight
  · exact anchoredTransition_triangle F hr hcover hheight hinj
  · exact anchoredTransition_witness F hr hcover hheight
  · exact anchoredTransition_visible F hr hcover hheight

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_transition_family do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in simultaneous nearby source transitions"
