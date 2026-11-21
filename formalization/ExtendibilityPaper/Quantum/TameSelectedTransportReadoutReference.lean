import ExtendibilityPaper.Quantum.TameSelectedReadoutReferencePropagation
import ExtendibilityPaper.Quantum.TameSelectedTransportAtlas
import ExtendibilityPaper.Quantum.ImmersedSourceComposition

/-!
# Reference propagation through the actual selected transport chart

The comparison channel chosen by the atlas already supplies its macro
preservation and protected-core laws. A native readout after that comparison
is exactly the pullback through the native inclusion followed by the actual
anchored source lift. The remaining hypotheses below concern those concrete
source images, not a quantum naturality or reference-preservation certificate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedTransportReadoutReference
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open ImmersedConstraints TameStateFamily TameCoreReadout FiniteSystem
open TameSelectedQuantumChart
universe u v w vH wH uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

/-- The native original-source readout, expressed in original coordinates
on both sides of its actual completed inclusion. -/
def nativeReadout {q : Point b R} {s : Point bH R}
    {c cH : ℝ} {hc : 0≤c} {hcR : c<R} {hcH : 0≤cH} {hcHR : cH<R}
    (j : SourceEmbedding (workingSource H q c hc hcR) (workingSource H s cH hcH hcHR))
    (hV : j.map '' visibleRegion b c ⊆ visibleRegion bH cH) :
    QChannel (OriginalBasis (H:=H) s) (OriginalBasis (H:=H) q) :=
  (SelectedSubsourceReadout.channel j hV).comp (fromOriginal cH hcH hcHR s)

section Chart
variable {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}
variable {data : BallDataOn H U R} {f : Point bH R} {KH : Set NH}
variable {p : BufferedRelativePoint f KH (8*r) U}
variable (C : Chart.{u,vH,wH,uA} data f KH hr hw hrR p)
variable {q s : BufferedRelativePoint f KH (8*r) U}
variable (hq : q∈C.domain) (hs : s∈C.domain)
variable {readout : Point b R} {c : ℝ} {hc : 0≤c} {hcR : c<R}
variable (j : SourceEmbedding (workingSource H readout c hc hcR)
  (workingSource H s.val (3*r) (by linarith) (by linarith)))
variable (hV : j.map '' visibleRegion b c ⊆ visibleRegion bH (3*r))

/-- The actual source inclusion used to read the target subsource before
the selected macro is returned to original host coordinates. -/
def transportedEmbedding : SourceEmbedding (workingSource H readout c hc hcR)
    (workingSource H q.val (8*r) (by linarith) hw) :=
  j.comp (C.anchor.embedding ⟨q.val,hq⟩ ⟨s.val,hs⟩)

theorem transportedEmbedding_isEmbedding (hj : IsEmbedding j.map) :
    IsEmbedding (transportedEmbedding C hq hs j).map :=
  (C.anchor.embedding_closed (H:=H) ⟨q.val,hq⟩ ⟨s.val,hs⟩).isEmbedding.comp hj

theorem transportedEmbedding_witness (K : Set N)
    (hW : j.map '' selectedWitnessRegion b c K (2*r) ⊆
      selectedWitnessRegion bH (3*r) KH (2*r)) :
    (transportedEmbedding C hq hs j).map '' selectedWitnessRegion b c K (2*r) ⊆
      TameSelectedMacroRecovery.cut q.val (8*r) KH (3*r) :=
  j.image_comp_subset _ hW (C.anchor.embedding_witness ⟨q.val,hq⟩ ⟨s.val,hs⟩)

/-- Exact factorization of the real selected comparison and a native readout.
It holds for every state and spectator, before any consistency assumptions. -/
theorem nativeReadout_channel_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) :
    ((nativeReadout j hV).ancilla A).mapState (((C.channel hq hs).ancilla A).mapState ρ) =
    ((SelectedSubsourceReadout.channel (transportedEmbedding C hq hs j)
      (j.image_comp_subset _ hV
        (TameSelectedWitnessRestriction.visible_subset_host _ KH
          (C.anchor.embedding_witness ⟨q.val,hq⟩ ⟨s.val,hs⟩)))).ancilla A).mapState
      (((C.macroChannel ⟨q.val,hq⟩ q.property.2).ancilla A).mapState ρ) := by
  change (((SelectedSubsourceReadout.channel j hV).comp
      (fromOriginal (3*r) (by linarith) (by linarith) s.val)).ancilla A).mapState
    ((((SelectedSubsourceReadout.channel (C.anchor.embedding ⟨q.val,hq⟩ ⟨s.val,hs⟩)
      (TameSelectedWitnessRestriction.visible_subset_host _ KH
        (C.anchor.embedding_witness ⟨q.val,hq⟩ ⟨s.val,hs⟩))).comp
      (C.macroChannel ⟨q.val,hq⟩ q.property.2)).ancilla A).mapState ρ) = _
  simp only [SelectedSubsourceReadout.channel, QChannel.mapState_ancilla_comp,
    fromOriginal_toOriginal_ancilla]
  exact congrArg (((toOriginal c hc hcR readout).ancilla A).mapState)
    (j.pullback_comp_ancilla_state _ hV _ A _)

/-- The same factorization is literally the forward channel of the atlas
identification. In particular it applies to the simultaneously chosen chart. -/
theorem nativeReadout_iso_forward_ancilla_state
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(packingBound d 32 : ℝ)^2)) (hKH : IsClopen KH)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) :
    ((nativeReadout j hV).ancilla A).mapState
      ((((C.iso hscale hmicro hsmall hKH hdata hq hs).forward).ancilla A).mapState ρ) =
    ((SelectedSubsourceReadout.channel (transportedEmbedding C hq hs j)
      (j.image_comp_subset _ hV
        (TameSelectedWitnessRestriction.visible_subset_host _ KH
          (C.anchor.embedding_witness ⟨q.val,hq⟩ ⟨s.val,hs⟩)))).ancilla A).mapState
      (((C.macroChannel ⟨q.val,hq⟩ q.property.2).ancilla A).mapState ρ) :=
  nativeReadout_channel_ancilla_state C hq hs j hV A ρ

end Chart

/-- A native readout remains the same finite-window reference after one
actual chart comparison. The chart's constructed macro supplies both quantum
laws; only native source inclusions and their protected-core containments
remain as geometric compatibility hypotheses. -/
theorem reference_of_chart_channel
    {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}
    {f : Point bH R} {KH : Set NH}
    {p : BufferedRelativePoint f KH (8*r) U}
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU)
    (C : Chart.{u,vH,wH,uA} (BallDataOn.ofFiniteState (R:=R) hU σ) f KH hr hw hrR p)
    {q s : BufferedRelativePoint f KH (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain)
    (readout : Point b R) (K : Set N)
    {micro : ℝ} (hscale : 512*r≤R)
    (hmicro : 0<micro) (hmicroMax : micro≤r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : readout.HasDataBuffer U (8*r))
    {c : ℝ} {hc : 0≤c} {hcR : c<R} (hcw : 2*r<c)
    (j : SourceEmbedding (workingSource H readout c hc hcR)
      (workingSource H s.val (3*r) (by linarith) (by linarith)))
    (hj : IsEmbedding j.map)
    (hV : j.map '' visibleRegion b c ⊆ visibleRegion bH (3*r))
    (hW : j.map '' selectedWitnessRegion b c K (2*r) ⊆
      selectedWitnessRegion bH (3*r) KH (2*r))
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    {B : Set (Completion bH (8*r))}
    (hBvisible : B⊆visibleRegion bH (8*r))
    (hB : InjOn (workingSource H q.val (8*r) (by linarith) hw).map B)
    (hBX : (workingSource H q.val (8*r) (by linarith) hw).map '' B ⊆ X₀)
    (hDB : (transportedEmbedding C hq hs j).map ''
      (original b c '' selectedDeepOriginal readout.collar K (5*r)) ⊆ B)
    (hDcore : (transportedEmbedding C hq hs j).map ''
      (original b c '' selectedDeepOriginal readout.collar K (5*r)) ⊆
      TameSelectedMacroRecovery.cut q.val (8*r) KH (-3*r))
    (hqw : InjOn (workingSource H readout c hc hcR).map (selectedWitnessRegion b c K (2*r)))
    (hqX : (workingSource H readout c hc hcR).map '' selectedWitnessRegion b c K (2*r) ⊆ X₀)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val))
    (hρ : ρ ∈ TameSelectedNearbyChannel.statesA (BallDataOn.ofFiniteState (R:=R) hU σ)
      KH hr hw hrR q.val A)
    (ρref : QState (A × H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref = (H.restriction hX hU hXU).mapState σ)
    (hknown : (((workingSource H q.val (8*r) (by linarith) hw).restriction hBvisible).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) hw q.val).ancilla A).mapState ρ) =
      ((FiniteEmbeddedWitness.toSource (workingSource H q.val (8*r) (by linarith) hw)
        hB hX hBX).ancilla A).mapState ρref) :
    ((nativeReadout j hV).ancilla A).mapState (((C.channel hq hs).ancilla A).mapState ρ) =
      ((FiniteSelectedReference.channel readout c hc hcR K r hX hqw hqX).ancilla A).mapState ρref := by
  rw [nativeReadout_channel_ancilla_state]
  exact TameSelectedReadoutReferencePropagation.reference_of_selected_macro
    q.val KH readout K hr hscale hmicro hmicroMax hK hbuffer hcw
    (transportedEmbedding C hq hs j) (transportedEmbedding_isEmbedding C hq hs j hj)
    hU hX hXU σ hdata (C.macroChannel ⟨q.val,hq⟩ q.property.2)
    (C.preserves ⟨q.val,hq⟩ q.property.2) (C.core ⟨q.val,hq⟩ q.property.2) hBvisible
    (transportedEmbedding_witness C hq hs j K hW) hB hBX hDB hDcore hqw hqX
    A ρ hρ ρref hmarginal hknown

end ExtendibilityPaper.TameSelectedTransportReadoutReference

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding_isEmbedding,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding_witness,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout_channel_ancilla_state,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout_iso_forward_ancilla_state,
    ``ExtendibilityPaper.TameSelectedTransportReadoutReference.reference_of_chart_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
