import ExtendibilityPaper.Quantum.ImmersedSourceConsistency
import ExtendibilityPaper.Quantum.ImmersedLocalWitness

/-!
# Buffered local uniqueness determines actual causal input marginals

Two consistent positive states on different hosts have equal marginals on a
region with subsingleton information convex, provided its entire witness
region lies in both hosts. Source embeddings transport that uniqueness to
the exact image. The enclosure and its uniqueness remain explicit here;
round-ball reconstruction and geometric enclosure supply them in applications.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem
universe u v w w'
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)

/-- Both restrictions have their own genuine positive witness on W. Hence
local IC uniqueness gives their equality without a common global state. -/
theorem restriction_eq_of_informationConvex_subsingleton
    {V W X Y : Set P} (hVW : V ⊆ W) (hWX : W ⊆ X) (hWY : W ⊆ Y) (hr : r ≤ R)
    (hu : (informationConvexOn s data V W hVW r hr).Subsingleton)
    (ρ : s.RegionState X) (hρ : IsConsistentOn s data X r hr ρ)
    (σ : s.RegionState Y) (hσ : IsConsistentOn s data Y r hr σ) :
    (s.restriction (hVW.trans hWX)).mapState ρ =
      (s.restriction (hVW.trans hWY)).mapState σ := by
  apply hu
  · exact ⟨(s.restriction hWX).mapState ρ, hρ.restrict s data hWX,
      s.restriction_trans hVW hWX ρ⟩
  · exact ⟨(s.restriction hWY).mapState σ, hσ.restrict s data hWY,
      s.restriction_trans hVW hWY σ⟩

/-- The same equality descends to any finite occurrence set in the visible
enclosure, such as the actual backwards causal base of a circuit. -/
theorem finite_restriction_eq_of_informationConvex_subsingleton
    {V W X Y : Set P} (hVW : V ⊆ W) (hWX : W ⊆ X) (hWY : W ⊆ Y) (hr : r ≤ R)
    (hu : (informationConvexOn s data V W hVW r hr).Subsingleton)
    (ρ : s.RegionState X) (hρ : IsConsistentOn s data X r hr ρ)
    (σ : s.RegionState Y) (hσ : IsConsistentOn s data Y r hr σ)
    (Q : Finset s.Occurrence) (hQV : Q ⊆ s.regionSites V) :
    restrictState (H := s.localBasis) (hQV.trans (s.regionSites_mono (hVW.trans hWX))) ρ =
      restrictState (H := s.localBasis) (hQV.trans (s.regionSites_mono (hVW.trans hWY))) σ := by
  have he := restriction_eq_of_informationConvex_subsingleton s data hVW hWX hWY hr hu ρ hρ σ hσ
  apply QState.ext
  have heval : (s.restriction (hVW.trans hWX)).toLinearMap ρ.val =
      (s.restriction (hVW.trans hWY)).toLinearMap σ.val := congrArg QState.val he
  have he' := congrArg (restriction (H := s.localBasis) hQV).toLinearMap heval
  change (restriction (H := s.localBasis)
      (hQV.trans (s.regionSites_mono (hVW.trans hWX)))).toLinearMap ρ.val =
    (restriction (H := s.localBasis)
      (hQV.trans (s.regionSites_mono (hVW.trans hWY)))).toLinearMap σ.val
  simpa only [Source.restriction, restriction_comp] using he'

namespace SourceEmbedding

variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q}

/-- An actual physical source embedding transports uniqueness to its exact
visible and full witness images, without identifying overlapping sheets. -/
theorem informationConvexOn_image_subsingleton (e : SourceEmbedding s t)
    (he : Topology.IsEmbedding e.map) (data : BallDataOn H U R)
    (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (hu : (informationConvexOn s data V W hVW r hr).Subsingleton) :
    (informationConvexOn t data (e.map '' V) (e.map '' W) (Set.image_mono hVW) r hr).Subsingleton :=
  (e.informationConvexOn_channelIso he data V W hVW hr).subsingleton_iff.mp hu

end SourceEmbedding
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.restriction_eq_of_informationConvex_subsingleton,
      ``ExtendibilityPaper.ImmersedConstraints.finite_restriction_eq_of_informationConvex_subsingleton,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_image_subsingleton] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
