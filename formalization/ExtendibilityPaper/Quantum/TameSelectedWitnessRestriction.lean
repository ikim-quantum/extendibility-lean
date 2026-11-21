import ExtendibilityPaper.Quantum.TameSelectedStateFamily
import ExtendibilityPaper.Quantum.TameNearbyWitnessRestriction

/-!
# Actual selected witnesses from an embedded consistent host

Only the selected exterior witness image is required inside the host. Its
positive density is obtained by partial trace and inverse source coordinates.
The visible output uses the existing nearby channel, uniformly in every
spectator and without an assumed full exterior witness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedWitnessRestriction
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem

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
variable (K : Set N)

theorem visible_subset_host {r : ℝ} {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W) :
    e.map '' visibleRegion b c ⊆ W :=
  (Set.image_mono (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).trans hW

/-- The actual selected positive witness, before any spectator is chosen. -/
def pulledWitnessChannel {r : ℝ} {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W) :
    QChannel ((workingSource H p a ha haR).RegionBasis W)
      (TameSelectedStateFamily.WitnessBasis (H := H) c hc hcR q K r) :=
  (e.fromTarget (selectedWitnessRegion b c K (2*r))).comp
    ((workingSource H p a ha haR).restriction hW)

/-- Its literal original readout is precisely the existing nearby channel,
as an identity on every operator. -/
theorem witnessReadout_pulledWitnessChannel {r : ℝ} {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (X : Operator ((workingSource H p a ha haR).RegionBasis W)) :
    (TameSelectedStateFamily.witnessReadout c hc hcR K r q).toLinearMap
      ((pulledWitnessChannel e K hW).toLinearMap X) =
    (TameNearbyWitnessRestriction.channel e (visible_subset_host e K hW)).toLinearMap X := by
  change (toOriginal c hc hcR q).toLinearMap
    (((workingSource H q c hc hcR).restriction
      (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).toLinearMap
      ((e.fromTarget (selectedWitnessRegion b c K (2*r))).toLinearMap
        (((workingSource H p a ha haR).restriction hW).toLinearMap X))) =
    (toOriginal c hc hcR q).toLinearMap
      ((e.fromTarget (visibleRegion b c)).toLinearMap
        (((workingSource H p a ha haR).restriction (visible_subset_host e K hW)).toLinearMap X))
  rw [e.restriction_fromTarget]
  apply congrArg (toOriginal c hc hcR q).toLinearMap
  apply congrArg (e.fromTarget (visibleRegion b c)).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hW)
    ((workingSource H p a ha haR).regionSites_mono
      (Set.image_mono (visibleRegion_subset_selectedWitnessRegion b c K (2*r)))) X

theorem witnessReadout_pulledWitnessChannel_ancilla {r : ℝ} {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis W)) :
    ((TameSelectedStateFamily.witnessReadout c hc hcR K r q).ancilla A).toLinearMap
      (((pulledWitnessChannel e K hW).ancilla A).toLinearMap X) =
    ((TameNearbyWitnessRestriction.channel e (visible_subset_host e K hW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (witnessReadout_pulledWitnessChannel e K hW (Matrix.bipartiteBlock X i j)) x) y

variable (he : IsEmbedding e.map) (data : BallDataOn H U R)
include he

/-- Every admitted reference branch contained in the selected witness is
tested, after literal restriction and inverse occurrence-coordinate change. -/
theorem pulledWitnessChannel_isConsistent {r : ℝ} (hrR : r ≤ R)
    {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (σ : (workingSource H p a ha haR).RegionState W)
    (hσ : IsConsistentOn (workingSource H p a ha haR) data W r hrR σ) :
    (pulledWitnessChannel e K hW).mapState σ ∈
      TameSelectedStateFamily.witnessSet data c hc hcR K r hrR q := by
  rw [pulledWitnessChannel, QChannel.mapState_comp]
  exact (e.isConsistentOn_fromTarget_iff he data _ hrR _).mp
    (IsConsistentOn.restrict _ data hσ hW)

/-- The unchanged physical witness channel retains arbitrary correlations
with the spectator while satisfying all selected-region reference tests. -/
theorem pulledWitnessChannel_mem_withAncilla {r : ℝ} (hrR : r ≤ R)
    {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p a ha haR).RegionBasis W))
    (hσ : σ ∈ (constraints (workingSource H p a ha haR) data W r hrR).witnessStatesWithAncilla A) :
    ((pulledWitnessChannel e K hW).ancilla A).mapState σ ∈
      TameSelectedStateFamily.witnessSetWithAncilla data c hc hcR A K r hrR q := by
  have h := pulledWitnessChannel_isConsistent e K he data hrR hW
    ((QChannel.traceLeft A ((workingSource H p a ha haR).RegionBasis W)).mapState σ) hσ
  change (QChannel.traceLeft A (TameSelectedStateFamily.WitnessBasis c hc hcR q K r)).mapState
    (((pulledWitnessChannel e K hW).ancilla A).mapState σ) ∈
      TameSelectedStateFamily.witnessSet data c hc hcR K r hrR q
  have ht :
      (QChannel.traceLeft A (TameSelectedStateFamily.WitnessBasis c hc hcR q K r)).mapState
        (((pulledWitnessChannel e K hW).ancilla A).mapState σ) =
      (pulledWitnessChannel e K hW).mapState
        ((QChannel.traceLeft A ((workingSource H p a ha haR).RegionBasis W)).mapState σ) :=
    QState.ext (ancilla_traceLeft (pulledWitnessChannel e K hW) σ.val)
  rw [ht]
  exact h

theorem channel_mem_stateSet {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (σ : (workingSource H p a ha haR).RegionState W)
    (hσ : IsConsistentOn (workingSource H p a ha haR) data W r hrR σ) :
    (TameNearbyWitnessRestriction.channel e (visible_subset_host e K hW)).mapState σ ∈
      TameSelectedStateFamily.stateSet data c hc hcR K hr hrR hw q := by
  apply (TameSelectedStateFamily.mem_stateSet_iff data c hc hcR K hr hrR hw q _).mpr
  exact ⟨_,pulledWitnessChannel_isConsistent e K he data hrR hW σ hσ,
    QState.ext (witnessReadout_pulledWitnessChannel e K hW σ.val)⟩

theorem channel_mem_stateSetWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {W : Set (Completion b a)}
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p a ha haR).RegionBasis W))
    (hσ : σ ∈ (constraints (workingSource H p a ha haR) data W r hrR).witnessStatesWithAncilla A) :
    ((TameNearbyWitnessRestriction.channel e (visible_subset_host e K hW)).ancilla A).mapState σ ∈
      TameSelectedStateFamily.stateSetWithAncilla data c hc hcR A K hr hrR hw q := by
  apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff data c hc hcR A K hr hrR hw q _).mpr
  exact ⟨_,pulledWitnessChannel_mem_withAncilla e K he data hrR hW A σ hσ,
    QState.ext (witnessReadout_pulledWitnessChannel_ancilla e K hW A σ.val)⟩

/-- A visible host input needs only its actual positive host witness;
the host need not contain the discarded exterior components. -/
theorem channel_mem_of_informationConvex {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {V W : Set (Completion b a)}
    (hV : e.map '' visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (ρ : (workingSource H p a ha haR).RegionState V)
    (hρ : ρ ∈ informationConvexOn (workingSource H p a ha haR) data V W hVW r hrR) :
    (TameNearbyWitnessRestriction.channel e hV).mapState ρ ∈
      TameSelectedStateFamily.stateSet data c hc hcR K hr hrR hw q := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  change (TameNearbyWitnessRestriction.channel e hV).mapState
    (((workingSource H p a ha haR).restriction hVW).mapState σ) ∈ _
  have heq : (TameNearbyWitnessRestriction.channel e hV).mapState
      (((workingSource H p a ha haR).restriction hVW).mapState σ) =
      (TameNearbyWitnessRestriction.channel e (hV.trans hVW)).mapState σ :=
    QState.ext (TameNearbyWitnessRestriction.channel_restrict e hV hVW σ.val)
  rw [heq]
  exact channel_mem_stateSet e K he data hr hrR hw hW σ hσ

theorem channel_mem_of_informationConvexWithAncilla {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    {V W : Set (Completion b a)}
    (hV : e.map '' visibleRegion b c ⊆ V) (hVW : V ⊆ W)
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p a ha haR).RegionBasis V))
    (hρ : ρ ∈ (constraints (workingSource H p a ha haR) data W r hrR).informationConvexWithAncilla A
      ((workingSource H p a ha haR).regionSites_mono hVW)) :
    ((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla data c hc hcR A K hr hrR hw q := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  change ((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState
    ((((workingSource H p a ha haR).restriction hVW).ancilla A).mapState σ) ∈ _
  have heq : ((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState
      ((((workingSource H p a ha haR).restriction hVW).ancilla A).mapState σ) =
      ((TameNearbyWitnessRestriction.channel e (hV.trans hVW)).ancilla A).mapState σ :=
    QState.ext (TameNearbyWitnessRestriction.channel_restrict_ancilla e hV hVW A σ.val)
  rw [heq]
  exact channel_mem_stateSetWithAncilla e K he data hr hrR hw hW A σ hσ

end ExtendibilityPaper.TameSelectedWitnessRestriction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameSelectedWitnessRestriction.visible_subset_host,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.witnessReadout_pulledWitnessChannel,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.witnessReadout_pulledWitnessChannel_ancilla,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel_isConsistent,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_stateSet,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_of_informationConvex,
      ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_of_informationConvexWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
