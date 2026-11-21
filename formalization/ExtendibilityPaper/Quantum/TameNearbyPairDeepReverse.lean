import ExtendibilityPaper.Quantum.TameNearbyComparisonPair
import ExtendibilityPaper.Geometry.WorkingCollarReverseDeep

/-! Both deep-core comparisons use the same nearby source embedding and its
literal inverse. Restricting a parameter neighborhood preserves every field
of the already constructed comparison pair. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyComparisonPair
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}

theorem Pair.backward_deep_cover_of_forward_reverse {p q : Point b R}
    {hr : 0 < r} {hwidth : 8*r < R} (P : Pair H p q hr hwidth)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r)) :
    original b (8*r) '' deepOriginal q.collar (5*r) ⊆
      P.backward.map '' (original b (3*r) '' deepOriginal p.collar (3*r)) := by
  rintro z ⟨m,hm,rfl⟩
  obtain ⟨x,hx,heq⟩ := hreverse ⟨original b (4*r) m,⟨m,hm,rfl⟩,rfl⟩
  have hinv : P.inverseFour.map (original b (3*r) x) = original b (4*r) m := by
    apply P.forward.injective
    rw [P.forward_inverse]
    exact heq
  refine ⟨original b (3*r) x,⟨x,hx,rfl⟩,?_⟩
  rw [P.backward_factor,hinv]
  rfl

/-- Shrink any actual jointly continuous comparison-pair family so both
deep-core containments hold for precisely those same maps. -/
theorem exists_open_pair_reverse (p : Point b R) (hr : 0 < r) (hwidth : 8*r < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (P : ∀ q : W, Pair H p q.val hr hwidth)
    (hcont : Continuous (fun qx : W × Completion b (4*r) => (P qx.1).forward.map qx.2))
    (hbase : ∀ x, (P ⟨p,hpW⟩).forward.map x = inclusion (by linarith : 4*r≤8*r) x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V,
        let Q := P ⟨q.val,hVW q.property⟩
        (Q.forward.map '' (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
          original b (8*r) '' deepOriginal p.collar (3*r)) ∧
        (original b (8*r) '' deepOriginal q.val.collar (5*r) ⊆
          Q.backward.map '' (original b (3*r) '' deepOriginal p.collar (3*r))) := by
  obtain ⟨V,hV,hpV,hVW,hreverse⟩ := p.exists_open_reverse_deep r hr hwidth W hW hpW
    (fun qx => (P qx.1).forward.map qx.2) hcont
    (fun q x => (P q).forward.physical x) hbase (fun q => (P q).forward.injective)
  refine ⟨V,hV,hpV,hVW,fun q => ⟨hreverse q,?_⟩⟩
  exact (P ⟨q.val,hVW q.property⟩).backward_deep_cover_of_forward_reverse (hreverse q)

end ExtendibilityPaper.TameNearbyComparisonPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameNearbyComparisonPair.Pair.backward_deep_cover_of_forward_reverse,
      ``ExtendibilityPaper.TameNearbyComparisonPair.exists_open_pair_reverse] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
