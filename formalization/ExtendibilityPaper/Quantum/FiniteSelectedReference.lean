import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.TameRelativeStateFamily

/-!
# Finite physical references in the selected tame information convex

A finite density supplies one actual positive witness on the selected source
host. Its visible marginal is expressed in the manuscript's original source
coordinates. The complete closed fixed-collar readout is the literal physical
restriction followed only by occurrence and reference-coordinate changes,
including all correlations with an arbitrary spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FiniteSelectedReference
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (p : Point b R) (a : ℝ) (ha : 0≤a) (haR : a<R) (K : Set N) (r : ℝ)
variable (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r) ⊆ U)

/-- The finite physical density is restricted to the actual selected host.
No state is assigned to unused completion points. -/
def witnessChannel : QChannel (H.RegionBasis U hU)
    (TameSelectedStateFamily.WitnessBasis (H:=H) a ha haR p K r) :=
  FiniteEmbeddedWitness.toSource (workingSource H p a ha haR) hW hU hWU

/-- One physical channel gives the original-coordinate reference before
choosing any state or spectator. -/
def channel : QChannel (H.RegionBasis U hU) (OriginalBasis (H:=H) p) :=
  (TameSelectedStateFamily.witnessReadout a ha haR K r p).comp
    (witnessChannel p a ha haR K r hU hW hWU)

/-- Every complete admitted branch is tested using the supplied finite
state's own ball references. -/
theorem witnessChannel_mem (σ : H.RegionState U hU) (hrR : r≤R) :
    (witnessChannel p a ha haR K r hU hW hWU).mapState σ ∈
      TameSelectedStateFamily.witnessSet (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR K r hrR p :=
  FiniteEmbeddedWitness.toSource_isConsistent (workingSource H p a ha haR) hW hU hWU σ hrR

theorem witnessChannel_mem_withAncilla (σ : H.RegionState U hU) (hrR : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((witnessChannel p a ha haR K r hU hW hWU).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.witnessSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR A K r hrR p :=
  FiniteEmbeddedWitness.toSource_mem_witnessStatesWithAncilla
    (workingSource H p a ha haR) hW hU hWU σ hrR A ρ hρ

/-- Actual selected information-convex membership in original coordinates. -/
theorem channel_mem_stateSet (σ : H.RegionState U hU) (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) :
    (channel p a ha haR K r hU hW hWU).mapState σ ∈
      TameSelectedStateFamily.stateSet (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR K hr hrR hw p := by
  apply (TameSelectedStateFamily.mem_stateSet_iff _ a ha haR K hr hrR hw p _).mpr
  refine ⟨(witnessChannel p a ha haR K r hU hW hWU).mapState σ,
    witnessChannel_mem p a ha haR K r hU hW hWU σ hrR,?_⟩
  exact (QChannel.mapState_comp _ _ σ).symm

/-- The same positive witness retains the complete joint spectator density. -/
theorem channel_mem_stateSetWithAncilla (σ : H.RegionState U hU)
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((channel p a ha haR K r hU hW hWU).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR A K hr hrR hw p := by
  apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff _ a ha haR A K hr hrR hw p _).mpr
  refine ⟨((witnessChannel p a ha haR K r hU hW hWU).ancilla A).mapState ρ,
    witnessChannel_mem_withAncilla p a ha haR K r hU hW hWU σ hrR A ρ hρ,?_⟩
  exact (QChannel.mapState_ancilla_comp _ _ _).symm

/-- The whole original subset lies in every selected host. -/
theorem originalSubset_subset (J : Set M) :
    original b a '' J ⊆ selectedWitnessRegion b a K (2*r) :=
  (original_image_subset_visible a J).trans (visibleRegion_subset_selectedWitnessRegion b a K (2*r))

/-- Direct physical restriction to an original subset, followed by its own
occurrence coordinates. -/
def subsetChannel (J : Set M) :
    QChannel (H.RegionBasis U hU) ((originalSource H p).RegionBasis J) :=
  ((originalEmbedding (H:=H) a ha haR p).fromTarget J).comp
    (FiniteEmbeddedWitness.toSource (workingSource H p a ha haR)
      (hW.mono (originalSubset_subset a K r J)) hU
      ((image_mono (originalSubset_subset a K r J)).trans hWU))

/-- Original-subset readout is exactly direct restriction of the finite
physical density, on every operator. -/
theorem originalSubsetReadout_channel (J : Set M) (X : Operator (H.RegionBasis U hU)) :
    (originalSubsetReadout p J).toLinearMap ((channel p a ha haR K r hU hW hWU).toLinearMap X) =
      (subsetChannel p a ha haR K r hU hW hWU J).toLinearMap X := by
  have h := TameNearbyFixedReadout.originalSubsetReadout_originalHostReadout
    (p:=p) (a:=a) (ha:=ha) (haR:=haR) J
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r))
    ((witnessChannel p a ha haR K r hU hW hWU).toLinearMap X)
  calc
    _ = ((originalEmbedding (H:=H) a ha haR p).fromTarget J).toLinearMap
        (((workingSource H p a ha haR).restriction
          (originalSubset_subset a K r J)).toLinearMap
            ((witnessChannel p a ha haR K r hU hW hWU).toLinearMap X)) := h
    _ = _ := congrArg ((originalEmbedding (H:=H) a ha haR p).fromTarget J).toLinearMap
      (FiniteEmbeddedWitness.restriction_toSource_operator (workingSource H p a ha haR)
        hW hU hWU (originalSubset_subset a K r J) X)

theorem originalSubsetReadout_channel_ancilla (J : Set M)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (X : Operator (A × H.RegionBasis U hU)) :
    ((originalSubsetReadout p J).ancilla A).toLinearMap
      (((channel p a ha haR K r hU hW hWU).ancilla A).toLinearMap X) =
      ((subsetChannel p a ha haR K r hU hW hWU J).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (originalSubsetReadout_channel p a ha haR K r hU hW hWU J
    (Matrix.bipartiteBlock X i j)) x) y

end ExtendibilityPaper.FiniteSelectedReference

namespace ExtendibilityPaper.FiniteSelectedReference
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (p : Region F)
variable (a : ℝ) (ha : 0≤a) (haR : a<R) (r : ℝ) (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p.val a ha haR).map
  (selectedWitnessRegion b a fixed (2*r)))
variable (hWU : (workingSource H p.val a ha haR).map ''
  selectedWitnessRegion b a fixed (2*r) ⊆ U)

/-- The finite physical state restricted to the complete closed collar and
expressed in the fixed reference basis. Only tensor coordinates change after
the literal physical partial trace. -/
def collarChannel : QChannel (H.RegionBasis U hU) (TameRelativeStateFamily.FixedBasis H F) :=
  (TameRelativeStateFamily.coordinates H F p).comp
    (subsetChannel p.val a ha haR fixed r hU hW hWU (Region.collar F p).region)

/-- The full closed-collar readout of the constructed reference is exactly
its direct physical readout, on every operator. -/
theorem readout_channel (X : Operator (H.RegionBasis U hU)) :
    (TameRelativeStateFamily.readout H F p).toLinearMap
      ((channel p.val a ha haR fixed r hU hW hWU).toLinearMap X) =
    (collarChannel F p a ha haR r hU hW hWU).toLinearMap X := by
  exact congrArg (TameRelativeStateFamily.coordinates H F p).toLinearMap
    (originalSubsetReadout_channel p.val a ha haR fixed r hU hW hWU (Region.collar F p).region X)

/-- Every spectator correlation is retained in the exact closed-collar
readout identity. -/
theorem readout_channel_ancilla (A : Type uA) [Fintype A] [DecidableEq A]
    (X : Operator (A × H.RegionBasis U hU)) :
    ((TameRelativeStateFamily.readout H F p).ancilla A).toLinearMap
      (((channel p.val a ha haR fixed r hU hW hWU).ancilla A).toLinearMap X) =
    ((collarChannel F p a ha haR r hU hW hWU).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (readout_channel F p a ha haR r hU hW hWU
    (Matrix.bipartiteBlock X i j)) x) y

/-- The actual finite reference belongs to the relative fiber of its literal
complete closed-collar marginal. No consistency certificate is assumed. -/
theorem channel_mem_relativeStateSet (σ : H.RegionState U hU)
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) :
    (channel p.val a ha haR fixed r hU hW hWU).mapState σ ∈
      TameRelativeStateFamily.stateSet F (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR hr hrR hw ((collarChannel F p a ha haR r hU hW hWU).mapState σ) p := by
  refine ⟨channel_mem_stateSet p.val a ha haR fixed r hU hW hWU σ hr hrR hw,?_⟩
  apply QState.ext
  exact readout_channel F p a ha haR r hU hW hWU σ.val

/-- A supplied joint purification, or any joint extension, supplies actual
membership in the full spectator/collar fiber with a selected positive
witness wholly inside the finite physical domain. -/
theorem channel_mem_relativeStateSetWithAncilla (σ : H.RegionState U hU)
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((channel p.val a ha haR fixed r hU hW hWU).ancilla A).mapState ρ ∈
      TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR hr hrR hw A
        (((collarChannel F p a ha haR r hU hW hWU).ancilla A).mapState ρ) p := by
  refine ⟨channel_mem_stateSetWithAncilla p.val a ha haR fixed r hU hW hWU
    σ hr hrR hw A ρ hρ,?_⟩
  apply QState.ext
  exact readout_channel_ancilla F p a ha haR r hU hW hWU A ρ.val

end ExtendibilityPaper.FiniteSelectedReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteSelectedReference.witnessChannel_mem,
      ``ExtendibilityPaper.FiniteSelectedReference.witnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_stateSet,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteSelectedReference.originalSubsetReadout_channel,
      ``ExtendibilityPaper.FiniteSelectedReference.originalSubsetReadout_channel_ancilla,
      ``ExtendibilityPaper.FiniteSelectedReference.readout_channel,
      ``ExtendibilityPaper.FiniteSelectedReference.readout_channel_ancilla,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_relativeStateSet,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_relativeStateSetWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
