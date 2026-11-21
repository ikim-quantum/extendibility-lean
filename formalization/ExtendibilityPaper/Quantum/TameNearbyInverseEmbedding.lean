import ExtendibilityPaper.Geometry.WorkingCollarLiftInverse
import ExtendibilityPaper.Quantum.TameNearbySourceEmbedding

/-! The reverse source embedding is the inverse of the same forward lift on
its covered range. It retains individual source occurrences and has a literal
composition identity, without a second choice of physical sheet. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbySourceEmbedding
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {p q : Point b R} {a c e : ℝ}
variable {hc : 0 ≤ c} {hcR : c < R} {he : 0 ≤ e} {heR : e < R}

/-- Actual reverse source map on a covered smaller completed witness. -/
def inverseSourceEmbedding
    (E : Completion b c → Completion b a) (hE : IsClosedEmbedding E)
    (hea : e ≤ a) (hcover : range (inclusion (b := b) hea) ⊆ range E)
    (hphys : ∀ x, p.completedMap a (E x) = q.completedMap c x) :
    ImmersedConstraints.SourceEmbedding (workingSource H p e he heR)
      (workingSource H q c hc hcR) :=
  ofCompletedLift (inverseLift E hea hcover)
    (isClosedEmbedding_inverseLift E hea hcover hE.isEmbedding)
    (inverseLift_physical p q E hea hcover hphys)

theorem inverseSourceEmbedding_right
    (E : Completion b c → Completion b a) (hE : IsClosedEmbedding E)
    (hea : e ≤ a) (hcover : range (inclusion (b := b) hea) ⊆ range E)
    (hphys : ∀ x, p.completedMap a (E x) = q.completedMap c x) (z : Completion b e) :
    E ((inverseSourceEmbedding (H := H) (hc := hc) (hcR := hcR) (he := he) (heR := heR)
      E hE hea hcover hphys).map z) = inclusion hea z :=
  inverseLift_right E hea hcover z

theorem inverseSourceEmbedding_isClosedEmbedding
    (E : Completion b c → Completion b a) (hE : IsClosedEmbedding E)
    (hea : e ≤ a) (hcover : range (inclusion (b := b) hea) ⊆ range E)
    (hphys : ∀ x, p.completedMap a (E x) = q.completedMap c x) :
    IsClosedEmbedding (inverseSourceEmbedding (H := H) (hc := hc) (hcR := hcR)
      (he := he) (heR := heR) E hE hea hcover hphys).map :=
  isClosedEmbedding_inverseLift E hea hcover hE.isEmbedding

end ExtendibilityPaper.TameNearbySourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameNearbySourceEmbedding.inverseSourceEmbedding,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.inverseSourceEmbedding_right,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.inverseSourceEmbedding_isClosedEmbedding] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
