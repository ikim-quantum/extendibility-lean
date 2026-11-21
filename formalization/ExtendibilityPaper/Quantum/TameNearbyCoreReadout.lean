import ExtendibilityPaper.Quantum.TameNearbyWitnessRestriction
import ExtendibilityPaper.Quantum.TameCoreReadout
import ExtendibilityPaper.Quantum.ImmersedSourceRoundTrip

/-!
# Literal original-subset readouts of the nearby witness channel

The channel already used to produce nearby consistent states has an exact
readout on every original source subset. Its input is the literal embedded
image of that subset, followed only by the inverse occurrence coordinates.
The identities hold on all operators, including arbitrary joint spectators.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameNearbyCoreReadout
open Geometry Geometry.TameParameterSpace TameStateFamily TameCoreReadout
open ImmersedConstraints FiniteSystem

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p q : Point b R} {a c : ℝ}
variable {ha : 0 ≤ a} {haR : a < R} {hc : 0 ≤ c} {hcR : c < R}
variable (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p a ha haR))

/-- The exact source occurrence region of the nearby original subset. -/
def subsetImage (K : Set M) : Set (WorkingCollar.Completion b a) :=
  e.map '' (WorkingCollar.original b c '' K)

theorem subsetImage_subset {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M) :
    subsetImage e K ⊆ V :=
  (Set.image_mono (original_image_subset_visible c K)).trans hV

/-- Inverse coordinates on the embedded subset; no discarded factors,
reference state, or spectator enters this channel. -/
def subsetCoordinates (K : Set M) :
    QChannel ((workingSource H p a ha haR).RegionBasis (subsetImage e K))
      ((originalSource H q).RegionBasis K) :=
  ((originalEmbedding (H := H) c hc hcR q).fromTarget K).comp
    (e.fromTarget (WorkingCollar.original b c '' K))

/-- The original-subset channel expressed entirely as a host restriction
and the two physical-label-preserving inverse occurrence changes. -/
def subsetReadout (K : Set M) {V : Set (WorkingCollar.Completion b a)}
    (hK : subsetImage e K ⊆ V) :
    QChannel ((workingSource H p a ha haR).RegionBasis V)
      ((originalSource H q).RegionBasis K) :=
  (subsetCoordinates e K).comp ((workingSource H p a ha haR).restriction hK)

/-- Naturality for the actual nearby channel, on every operator. -/
theorem originalSubsetReadout_channel {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (X : Operator ((workingSource H p a ha haR).RegionBasis V)) :
    (originalSubsetReadout q K).toLinearMap
        ((TameNearbyWitnessRestriction.channel e hV).toLinearMap X) =
      (subsetReadout e K (subsetImage_subset e hV K)).toLinearMap X := by
  change (originalSubsetReadout q K).toLinearMap
    ((toOriginal c hc hcR q).toLinearMap
      ((e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
        (((workingSource H p a ha haR).restriction hV).toLinearMap X))) = _
  rw [originalSubsetReadout_toOriginal, e.restriction_fromTarget]
  change ((originalEmbedding (H := H) c hc hcR q).fromTarget K).toLinearMap
    ((e.fromTarget (WorkingCollar.original b c '' K)).toLinearMap
      (((workingSource H p a ha haR).restriction
        (Set.image_mono (original_image_subset_visible c K))).toLinearMap
        (((workingSource H p a ha haR).restriction hV).toLinearMap X))) =
    ((originalEmbedding (H := H) c hc hcR q).fromTarget K).toLinearMap
      ((e.fromTarget (WorkingCollar.original b c '' K)).toLinearMap
        (((workingSource H p a ha haR).restriction
          (subsetImage_subset e hV K)).toLinearMap X))
  apply congrArg ((originalEmbedding (H := H) c hc hcR q).fromTarget K).toLinearMap
  apply congrArg (e.fromTarget (WorkingCollar.original b c '' K)).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hV)
    ((workingSource H p a ha haR).regionSites_mono
      (Set.image_mono (original_image_subset_visible c K))) X

theorem originalSubsetReadout_channel_ancilla {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis V)) :
    ((originalSubsetReadout q K).ancilla A).toLinearMap
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).toLinearMap X) =
      ((subsetReadout e K (subsetImage_subset e hV K)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (originalSubsetReadout_channel e hV K (Matrix.bipartiteBlock X i j)) x) y

theorem originalSubsetReadout_channel_state {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (ρ : (workingSource H p a ha haR).RegionState V) :
    (originalSubsetReadout q K).mapState
        ((TameNearbyWitnessRestriction.channel e hV).mapState ρ) =
      (subsetReadout e K (subsetImage_subset e hV K)).mapState ρ :=
  QState.ext (originalSubsetReadout_channel e hV K ρ.val)

theorem originalSubsetReadout_channel_ancilla_state {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p a ha haR).RegionBasis V)) :
    ((originalSubsetReadout q K).ancilla A).mapState
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState ρ) =
      ((subsetReadout e K (subsetImage_subset e hV K)).ancilla A).mapState ρ :=
  QState.ext (originalSubsetReadout_channel_ancilla e hV K A ρ.val)

/-- The exact nearby subset readout factors through any containing core. -/
theorem subsetReadout_restrict (K : Set M) {D V : Set (WorkingCollar.Completion b a)}
    (hKD : subsetImage e K ⊆ D) (hDV : D ⊆ V)
    (X : Operator ((workingSource H p a ha haR).RegionBasis V)) :
    (subsetReadout e K hKD).toLinearMap
        (((workingSource H p a ha haR).restriction hDV).toLinearMap X) =
      (subsetReadout e K (hKD.trans hDV)).toLinearMap X := by
  change (subsetCoordinates e K).toLinearMap
    (((workingSource H p a ha haR).restriction hKD).toLinearMap
      (((workingSource H p a ha haR).restriction hDV).toLinearMap X)) =
    (subsetCoordinates e K).toLinearMap
      (((workingSource H p a ha haR).restriction (hKD.trans hDV)).toLinearMap X)
  apply congrArg (subsetCoordinates e K).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hDV)
    ((workingSource H p a ha haR).regionSites_mono hKD) X

/-- Any host channel which fixes the containing core gives the identical
nearby subset readout. This consumes an all-operator physical identity. -/
theorem originalSubsetReadout_channel_of_core_preserved
    {D V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (hKD : subsetImage e K ⊆ D) (hDV : D ⊆ V) (hDW : D ⊆ W)
    (Φ : QChannel ((workingSource H p a ha haR).RegionBasis W)
      ((workingSource H p a ha haR).RegionBasis V))
    (hΦ : ∀ X, ((workingSource H p a ha haR).restriction hDV).toLinearMap
      (Φ.toLinearMap X) = ((workingSource H p a ha haR).restriction hDW).toLinearMap X)
    (X : Operator ((workingSource H p a ha haR).RegionBasis W)) :
    (originalSubsetReadout q K).toLinearMap
        ((TameNearbyWitnessRestriction.channel e hV).toLinearMap (Φ.toLinearMap X)) =
      (subsetReadout e K (hKD.trans hDW)).toLinearMap X := by
  rw [originalSubsetReadout_channel]
  calc
    _ = (subsetReadout e K hKD).toLinearMap
        (((workingSource H p a ha haR).restriction hDV).toLinearMap (Φ.toLinearMap X)) :=
      (subsetReadout_restrict e K hKD hDV _).symm
    _ = (subsetReadout e K hKD).toLinearMap
        (((workingSource H p a ha haR).restriction hDW).toLinearMap X) := by rw [hΦ]
    _ = _ := subsetReadout_restrict e K hKD hDW X

theorem originalSubsetReadout_channel_of_core_preserved_ancilla
    {D V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (K : Set M)
    (hKD : subsetImage e K ⊆ D) (hDV : D ⊆ V) (hDW : D ⊆ W)
    (Φ : QChannel ((workingSource H p a ha haR).RegionBasis W)
      ((workingSource H p a ha haR).RegionBasis V))
    (hΦ : ∀ X, ((workingSource H p a ha haR).restriction hDV).toLinearMap
      (Φ.toLinearMap X) = ((workingSource H p a ha haR).restriction hDW).toLinearMap X)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis W)) :
    ((originalSubsetReadout q K).ancilla A).toLinearMap
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).toLinearMap
          ((Φ.ancilla A).toLinearMap X)) =
      ((subsetReadout e K (hKD.trans hDW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (originalSubsetReadout_channel_of_core_preserved e hV K hKD hDV hDW Φ hΦ
      (Matrix.bipartiteBlock X i j)) x) y

end ExtendibilityPaper.TameNearbyCoreReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyCoreReadout.subsetCoordinates,
      ``ExtendibilityPaper.TameNearbyCoreReadout.originalSubsetReadout_channel,
      ``ExtendibilityPaper.TameNearbyCoreReadout.originalSubsetReadout_channel_ancilla,
      ``ExtendibilityPaper.TameNearbyCoreReadout.subsetReadout_restrict,
      ``ExtendibilityPaper.TameNearbyCoreReadout.originalSubsetReadout_channel_of_core_preserved,
      ``ExtendibilityPaper.TameNearbyCoreReadout.originalSubsetReadout_channel_of_core_preserved_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
