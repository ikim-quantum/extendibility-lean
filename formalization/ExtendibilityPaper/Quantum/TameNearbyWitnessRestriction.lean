import ExtendibilityPaper.Quantum.TameStateFamilyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla

/-!
# Actual nearby readouts from positive consistent host witnesses

A physical source embedding places the nearby full strict outer witness
inside a host. Partial trace and inverse occurrence coordinates construct
its positive witness and prove every original local constraint. The visible
readout lands in the nearby parameter's original occurrence coordinates.
One physical channel is fixed before choosing a spectator or state.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameNearbyWitnessRestriction
open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints FiniteSystem

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {a c : ℝ}
variable {ha : 0 ≤ a} {haR : a < R} {hc : 0 ≤ c} {hcR : c < R}
variable (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p a ha haR))

theorem visible_subset_host {r : ℝ} (hr : 0 < r) {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W) :
    e.map '' WorkingCollar.visibleRegion b c ⊆ W :=
  (Set.image_mono (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity))).trans hW

/-- Restrict to the nearby visible image and return its original occurrence
coordinates. No data, witness radius, or auxiliary system enters this channel. -/
def channel {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) :
    QChannel ((workingSource H p a ha haR).RegionBasis V) (OriginalBasis (H := H) q) :=
  (toOriginal c hc hcR q).comp
    ((e.fromTarget (WorkingCollar.visibleRegion b c)).comp
      ((workingSource H p a ha haR).restriction hV))

/-- The nearby positive witness is an explicit channel output. -/
def pulledWitnessChannel {r : ℝ} {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W) :
    QChannel ((workingSource H p a ha haR).RegionBasis W) (WitnessBasis (H := H) c hc hcR q r) :=
  (e.fromTarget (WorkingCollar.witnessRegion b c (2*r))).comp
    ((workingSource H p a ha haR).restriction hW)

variable (he : IsEmbedding e.map) (data : BallDataOn H U R)
include he

theorem pulledWitnessChannel_isConsistent {r : ℝ} (hrR : r ≤ R)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (σ : (workingSource H p a ha haR).RegionState W)
    (hσ : IsConsistentOn (workingSource H p a ha haR) data W r hrR σ) :
    (pulledWitnessChannel e hW).mapState σ ∈ witnessSet data c hc hcR r hrR q := by
  rw [pulledWitnessChannel, QChannel.mapState_comp]
  exact (e.isConsistentOn_fromTarget_iff he data _ hrR _).mp
    (IsConsistentOn.restrict _ data hσ hW)

/-- The same witness channel carries arbitrary joint input correlations. -/
theorem pulledWitnessChannel_mem_withAncilla {r : ℝ} (hrR : r ≤ R)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p a ha haR).RegionBasis W))
    (hσ : σ ∈ (constraints (workingSource H p a ha haR) data W r hrR).witnessStatesWithAncilla A) :
    ((pulledWitnessChannel e hW).ancilla A).mapState σ ∈
      witnessSetWithAncilla data c hc hcR A r hrR q := by
  have h := pulledWitnessChannel_isConsistent e he data hrR hW
    ((QChannel.traceLeft A ((workingSource H p a ha haR).RegionBasis W)).mapState σ) hσ
  change (QChannel.traceLeft A (WitnessBasis (H := H) c hc hcR q r)).mapState
    (((pulledWitnessChannel e hW).ancilla A).mapState σ) ∈ witnessSet data c hc hcR r hrR q
  have ht : (QChannel.traceLeft A (WitnessBasis (H := H) c hc hcR q r)).mapState
      (((pulledWitnessChannel e hW).ancilla A).mapState σ) =
      (pulledWitnessChannel e hW).mapState
        ((QChannel.traceLeft A ((workingSource H p a ha haR).RegionBasis W)).mapState σ) :=
    QState.ext (ancilla_traceLeft (pulledWitnessChannel e hW) σ.val)
  rw [ht]
  exact h

omit he data in
/-- The displayed positive witness has exactly the requested visible
readout, as an identity on all operators. -/
theorem witnessReadout_pulledWitnessChannel {r : ℝ} (hr : 0 < r)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (X : Operator ((workingSource H p a ha haR).RegionBasis W)) :
    (witnessReadout c hc hcR hr q).toLinearMap ((pulledWitnessChannel e hW).toLinearMap X) =
      (channel e (visible_subset_host e hr hW)).toLinearMap X := by
  change (toOriginal c hc hcR q).toLinearMap
    (((workingSource H q c hc hcR).restriction
      (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity))).toLinearMap
      ((e.fromTarget (WorkingCollar.witnessRegion b c (2*r))).toLinearMap
        (((workingSource H p a ha haR).restriction hW).toLinearMap X))) =
    (toOriginal c hc hcR q).toLinearMap
      ((e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
        (((workingSource H p a ha haR).restriction (visible_subset_host e hr hW)).toLinearMap X))
  rw [e.restriction_fromTarget]
  apply congrArg (toOriginal c hc hcR q).toLinearMap
  apply congrArg (e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hW)
    ((workingSource H p a ha haR).regionSites_mono
      (Set.image_mono (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity)))) X

omit he data in
theorem witnessReadout_pulledWitnessChannel_ancilla {r : ℝ} (hr : 0 < r)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis W)) :
    ((witnessReadout c hc hcR hr q).ancilla A).toLinearMap
        (((pulledWitnessChannel e hW).ancilla A).toLinearMap X) =
      ((channel e (visible_subset_host e hr hW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (witnessReadout_pulledWitnessChannel e hr hW (Matrix.bipartiteBlock X i j)) x) y

theorem channel_mem_stateSet {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (σ : (workingSource H p a ha haR).RegionState W)
    (hσ : IsConsistentOn (workingSource H p a ha haR) data W r hrR σ) :
    (channel e (visible_subset_host e hr hW)).mapState σ ∈
      stateSet data c hc hcR hr hrR hw q := by
  apply (mem_stateSet_iff data c hc hcR hr hrR hw q _).mpr
  exact ⟨_,pulledWitnessChannel_isConsistent e he data hrR hW σ hσ,
    QState.ext (witnessReadout_pulledWitnessChannel e hr hW σ.val)⟩

theorem channel_mem_stateSetWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {W : Set (WorkingCollar.Completion b a)}
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p a ha haR).RegionBasis W))
    (hσ : σ ∈ (constraints (workingSource H p a ha haR) data W r hrR).witnessStatesWithAncilla A) :
    ((channel e (visible_subset_host e hr hW)).ancilla A).mapState σ ∈
      stateSetWithAncilla data c hc hcR A hr hrR hw q := by
  apply (mem_stateSetWithAncilla_iff data c hc hcR A hr hrR hw q _).mpr
  exact ⟨_,pulledWitnessChannel_mem_withAncilla e he data hrR hW A σ hσ,
    QState.ext (witnessReadout_pulledWitnessChannel_ancilla e hr hW A σ.val)⟩

omit he data in
/-- A smaller visible input gives the identical readout from the full host. -/
theorem channel_restrict {V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (X : Operator ((workingSource H p a ha haR).RegionBasis W)) :
    (channel e hV).toLinearMap (((workingSource H p a ha haR).restriction hVW).toLinearMap X) =
      (channel e (hV.trans hVW)).toLinearMap X := by
  change (toOriginal c hc hcR q).toLinearMap
    ((e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
      (((workingSource H p a ha haR).restriction hV).toLinearMap
        (((workingSource H p a ha haR).restriction hVW).toLinearMap X))) =
    (toOriginal c hc hcR q).toLinearMap
      ((e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
        (((workingSource H p a ha haR).restriction (hV.trans hVW)).toLinearMap X))
  apply congrArg (toOriginal c hc hcR q).toLinearMap
  apply congrArg (e.fromTarget (WorkingCollar.visibleRegion b c)).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hVW)
    ((workingSource H p a ha haR).regionSites_mono hV) X

omit he data in
theorem channel_restrict_ancilla {V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis W)) :
    ((channel e hV).ancilla A).toLinearMap
        ((((workingSource H p a ha haR).restriction hVW).ancilla A).toLinearMap X) =
      ((channel e (hV.trans hVW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (channel_restrict e hV hVW (Matrix.bipartiteBlock X i j)) x) y

/-- The input need only have a positive host witness. The visible image
and the full nearby witness image may use different containment bounds. -/
theorem channel_mem_of_informationConvex {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (ρ : (workingSource H p a ha haR).RegionState V)
    (hρ : ρ ∈ informationConvexOn (workingSource H p a ha haR) data V W hVW r hrR) :
    (channel e hV).mapState ρ ∈ stateSet data c hc hcR hr hrR hw q := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  change (channel e hV).mapState (((workingSource H p a ha haR).restriction hVW).mapState σ) ∈ _
  have heq : (channel e hV).mapState (((workingSource H p a ha haR).restriction hVW).mapState σ) =
      (channel e (hV.trans hVW)).mapState σ := QState.ext (channel_restrict e hV hVW σ.val)
  rw [heq]
  exact channel_mem_stateSet e he data hr hrR hw hW σ hσ

theorem channel_mem_of_informationConvexWithAncilla {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {V W : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p a ha haR).RegionBasis V))
    (hρ : ρ ∈ (constraints (workingSource H p a ha haR) data W r hrR).informationConvexWithAncilla A
      ((workingSource H p a ha haR).regionSites_mono hVW)) :
    ((channel e hV).ancilla A).mapState ρ ∈ stateSetWithAncilla data c hc hcR A hr hrR hw q := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  change ((channel e hV).ancilla A).mapState
    ((((workingSource H p a ha haR).restriction hVW).ancilla A).mapState σ) ∈ _
  have heq : ((channel e hV).ancilla A).mapState
      ((((workingSource H p a ha haR).restriction hVW).ancilla A).mapState σ) =
      ((channel e (hV.trans hVW)).ancilla A).mapState σ :=
    QState.ext (channel_restrict_ancilla e hV hVW A σ.val)
  rw [heq]
  exact channel_mem_stateSetWithAncilla e he data hr hrR hw hW A σ hσ

end ExtendibilityPaper.TameNearbyWitnessRestriction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyWitnessRestriction.channel,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.pulledWitnessChannel_isConsistent,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.pulledWitnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.witnessReadout_pulledWitnessChannel,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.channel_restrict_ancilla,
      ``ExtendibilityPaper.TameNearbyWitnessRestriction.channel_mem_of_informationConvexWithAncilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
