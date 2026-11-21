import ExtendibilityPaper.Quantum.TameSelectedAnchoredCorePreservation
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality

/-!
# One-step propagation of a physical readout reference

The source manifolds of the host and readout may differ. The intermediate
geometric hypotheses name the actual completed readout embedding, the image
of its selected depth-five core, and its containment in both the host's
protected cut and a region with a known physical reference. No commuting
transport square or equality of the new deep readout is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedReadoutReferencePropagation
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open ImmersedConstraints TameStateFamily TameCoreReadout FiniteSystem
universe u v w z uA vH wH

section PhysicalPullback
variable {E : Type*} [MetricSpace E] [ProperSpace E]
  {H : AmbientSpinSystem E}
  {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
  [TopologicalSpace Q] [CompactSpace Q]
  {s : Source H P} {t : Source H Q}

/-- Actual source pullback of a finite physical reference on a containing
region is its direct reference, including every spectator correlation. -/
theorem pullback_toSource_ancilla_state (e : SourceEmbedding s t)
    {V : Set P} {B : Set Q} (hVB : e.map '' V ⊆ B)
    (hB : InjOn t.map B) {X : Set E} (hX : Bornology.IsBounded X)
    (hBX : t.map '' B ⊆ X)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X hX)) :
    ((e.pullback hVB).ancilla A).mapState
      (((FiniteEmbeddedWitness.toSource t hB hX hBX).ancilla A).mapState ρ) =
    ((FiniteEmbeddedWitness.toSource s
      (FiniteEmbeddedSourceNaturality.source_injOn e V (hB.mono hVB)) hX
      (FiniteEmbeddedSourceNaturality.source_image_subset e V ((image_mono hVB).trans hBX))).ancilla A).mapState ρ := by
  rw [SourceEmbedding.pullback,QChannel.mapState_ancilla_comp,
    FiniteEmbeddedWitness.restriction_toSource_ancilla]
  exact FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state e V
    (hB.mono hVB) hX ((image_mono hVB).trans hBX) A ρ

/-- Equality in a native readout is equivalent to the literal host-region
reference after undoing its invertible occurrence coordinates. -/
theorem restriction_reference_of_pullback_reference (e : SourceEmbedding s t)
    {V : Set P} {W : Set Q} (hV : e.map '' V ⊆ W)
    (hB : InjOn t.map (e.map '' V))
    {X : Set E} (hX : Bornology.IsBounded X) (hBX : t.map '' (e.map '' V) ⊆ X)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis W)) (ρref : QState (A × H.RegionBasis X hX))
    (hknown : ((e.pullback hV).ancilla A).mapState ρ =
      ((FiniteEmbeddedWitness.toSource s
        (FiniteEmbeddedSourceNaturality.source_injOn e V hB) hX
        (FiniteEmbeddedSourceNaturality.source_image_subset e V hBX)).ancilla A).mapState ρref) :
    ((t.restriction hV).ancilla A).mapState ρ =
      ((FiniteEmbeddedWitness.toSource t hB hX hBX).ancilla A).mapState ρref := by
  have hinv : Function.LeftInverse ((e.toTarget V).ancilla A).mapState
      ((e.fromTarget V).ancilla A).mapState := fun σ =>
    QState.ext (e.toTarget_fromTarget_ancilla V A σ.val)
  apply hinv.injective
  exact hknown.trans
    (FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state e V hB hX hBX A ρref).symm

/-- Reference propagation through an actually preserved occurrence subset.
The input reference is specified on the larger old readout region B. -/
theorem pullback_of_preserved_reference (e : SourceEmbedding s t)
    {V : Set P} {B W O : Set Q} (hVB : e.map '' V ⊆ B) (hBW : B⊆W)
    (hVO : e.map '' V ⊆ O) (hB : InjOn t.map B)
    {X : Set E} (hX : Bornology.IsBounded X) (hBX : t.map '' B ⊆ X)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρold : QState (A × t.RegionBasis W)) (ρnew : QState (A × t.RegionBasis O))
    (ρref : QState (A × H.RegionBasis X hX))
    (hpres : ((t.restriction hVO).ancilla A).mapState ρnew =
      ((t.restriction (hVB.trans hBW)).ancilla A).mapState ρold)
    (hknown : ((t.restriction hBW).ancilla A).mapState ρold =
      ((FiniteEmbeddedWitness.toSource t hB hX hBX).ancilla A).mapState ρref) :
    ((e.pullback hVO).ancilla A).mapState ρnew =
    ((FiniteEmbeddedWitness.toSource s
      (FiniteEmbeddedSourceNaturality.source_injOn e V (hB.mono hVB)) hX
      (FiniteEmbeddedSourceNaturality.source_image_subset e V ((image_mono hVB).trans hBX))).ancilla A).mapState ρref := by
  calc
    _ = ((e.pullback (hVB.trans hBW)).ancilla A).mapState ρold := by
      simp only [SourceEmbedding.pullback,QChannel.mapState_ancilla_comp]
      rw [hpres]
    _ = ((e.pullback hVB).ancilla A).mapState
        (((t.restriction hBW).ancilla A).mapState ρold) := by
      apply QState.ext
      exact (e.pullback_restriction_ancilla hVB hBW A ρold.val).symm
    _ = _ := by
      rw [hknown]
      exact pullback_toSource_ancilla_state e hVB hB hX hBX A ρref
end PhysicalPullback

section Readout
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type z} [TopologicalSpace P] [CompactSpace P] {t : Source H P}
variable (q : Point b R) {c : ℝ} {hc : 0≤c} {hcR : c<R}
variable (e : SourceEmbedding (workingSource H q c hc hcR) t)

/-- A readout on a different source manifold still has the literal
restriction to the embedded original-subset occurrences. -/
theorem originalSubset_channel {W : Set P}
    (hV : e.map '' visibleRegion b c ⊆ W) (J : Set M)
    (X : Operator (t.RegionBasis W)) :
    (originalSubsetReadout q J).toLinearMap
      ((SelectedSubsourceReadout.channel e hV).toLinearMap X) =
    ((originalEmbedding (H:=H) c hc hcR q).fromTarget J).toLinearMap
      ((e.pullback ((image_mono (original_image_subset_visible c J)).trans hV)).toLinearMap X) := by
  change (originalSubsetReadout q J).toLinearMap
    ((toOriginal c hc hcR q).toLinearMap ((e.pullback hV).toLinearMap X)) = _
  rw [originalSubsetReadout_toOriginal,e.restriction_pullback]

theorem originalSubset_channel_ancilla_state {W : Set P}
    (hV : e.map '' visibleRegion b c ⊆ W) (J : Set M)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis W)) :
    ((originalSubsetReadout q J).ancilla A).mapState
      (((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ) =
    (((originalEmbedding (H:=H) c hc hcR q).fromTarget J).ancilla A).mapState
      (((e.pullback ((image_mono (original_image_subset_visible c J)).trans hV)).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (originalSubset_channel q e hV J (Matrix.bipartiteBlock ρ.val i j)) x) y


/-- A reference equation in a completed native readout supplies exactly
its host-image reference equation needed for the next propagation step. -/
theorem known_reference_on_visible_image {W : Set P}
    (hV : e.map '' visibleRegion b c ⊆ W)
    (hB : InjOn t.map (e.map '' visibleRegion b c))
    {X : Set (Ambient d)} (hX : Bornology.IsBounded X)
    (hBX : t.map '' (e.map '' visibleRegion b c) ⊆ X)
    (K : Set N) (r : ℝ)
    (hqw : InjOn (workingSource H q c hc hcR).map (selectedWitnessRegion b c K (2*r)))
    (hqX : (workingSource H q c hc hcR).map '' selectedWitnessRegion b c K (2*r) ⊆ X)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis W)) (ρref : QState (A × H.RegionBasis X hX))
    (hknown : ((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ =
      ((FiniteSelectedReference.channel q c hc hcR K r hX hqw hqX).ancilla A).mapState ρref) :
    ((t.restriction hV).ancilla A).mapState ρ =
      ((FiniteEmbeddedWitness.toSource t hB hX hBX).ancilla A).mapState ρref := by
  apply restriction_reference_of_pullback_reference e hV hB hX hBX A ρ ρref
  have hh := congrArg ((fromOriginal c hc hcR q).ancilla A).mapState hknown
  change ((fromOriginal c hc hcR q).ancilla A).mapState
      (((toOriginal c hc hcR q).ancilla A).mapState (((e.pullback hV).ancilla A).mapState ρ)) =
    ((fromOriginal c hc hcR q).ancilla A).mapState
      (((toOriginal c hc hcR q).ancilla A).mapState
        ((((workingSource H q c hc hcR).restriction
          (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).ancilla A).mapState
          (((FiniteEmbeddedWitness.toSource (workingSource H q c hc hcR) hqw hX hqX).ancilla A).mapState ρref))) at hh
  rw [fromOriginal_toOriginal_ancilla,fromOriginal_toOriginal_ancilla] at hh
  exact hh.trans (FiniteEmbeddedWitness.restriction_toSource_ancilla
    (workingSource H q c hc hcR) hqw hX hqX
    (visibleRegion_subset_selectedWitnessRegion b c K (2*r)) A ρref)

variable {U X₀ : Set (Ambient d)}

/-- An actual selected readout equals its physical reference once its
selected deep core lies in a preserved part of the old reference region.
All new-state membership is derived from the supplied positive host witness. -/
theorem reference_of_preserved_core
    (K : Set N) {r micro : ℝ} (hr : 0<r) (hscale : 512*r≤R)
    (hmicro : 0<micro) (hmicroMax : micro≤r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : q.HasDataBuffer U (8*r))
    (hcw : 2*r<c) (he : IsEmbedding e.map)
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    {B W O : Set P} (hBW : B⊆W)
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ O)
    (hB : InjOn t.map B) (hBX : t.map '' B ⊆ X₀)
    (hDB : e.map '' (original b c '' selectedDeepOriginal q.collar K (5*r)) ⊆ B)
    (hqw : InjOn (workingSource H q c hc hcR).map (selectedWitnessRegion b c K (2*r)))
    (hqX : (workingSource H q c hc hcR).map '' selectedWitnessRegion b c K (2*r) ⊆ X₀)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρold : QState (A × t.RegionBasis W)) (ρnew : QState (A × t.RegionBasis O))
    (ρref : QState (A × H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref = (H.restriction hX hU hXU).mapState σ)
    (hnew : ρnew ∈ (constraints t (BallDataOn.ofFiniteState (R:=R) hU σ) O r
      (by linarith)).witnessStatesWithAncilla A)
    (hpres : ((t.restriction
      ((image_mono (FiniteSelectedReference.originalSubset_subset c K r
        (selectedDeepOriginal q.collar K (5*r)))).trans hW)).ancilla A).mapState ρnew =
      ((t.restriction (hDB.trans hBW)).ancilla A).mapState ρold)
    (hknown : ((t.restriction hBW).ancilla A).mapState ρold =
      ((FiniteEmbeddedWitness.toSource t hB hX hBX).ancilla A).mapState ρref) :
    ((SelectedSubsourceReadout.channel e
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).trans hW)).ancilla A).mapState ρnew =
      ((FiniteSelectedReference.channel q c hc hcR K r hX hqw hqX).ancilla A).mapState ρref := by
  let J := selectedDeepOriginal q.collar K (5*r)
  let hV := (image_mono (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).trans hW
  have hn := SelectedSubsourceReadout.channel_mem_stateSetWithAncilla e K he
    (BallDataOn.ofFiniteState (R:=R) hU σ) hW hr (by linarith) hcw A ρnew hnew
  have hf := FiniteSelectedReferenceWindow.channel_mem_stateSetWithAncilla q c hc hcR K r
    hU hX hXU hqw hqX σ hr (by linarith) hcw A ρref hmarginal
  have hw : 8*r<R := by linarith
  rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq hc hcR (by positivity : 0≤8*r) hw
    (BallDataOn.ofFiniteState (R:=R) hU σ) A K hr (by linarith) hcw (by linarith) q] at hn hf
  apply TameSelectedAnchoredCoreReadout.selectedOriginalReadout_injOn q K
    (BallDataOn.ofFiniteState (R:=R) hU σ) hr hscale hmicro hmicroMax hK hbuffer hdata A hn hf
  change ((originalSubsetReadout q J).ancilla A).mapState _ = _
  rw [originalSubset_channel_ancilla_state q e hV J]
  have hprop := pullback_of_preserved_reference e hDB hBW
    ((image_mono (FiniteSelectedReference.originalSubset_subset c K r J)).trans hW)
    hB hX hBX A ρold ρnew ρref hpres hknown
  rw [hprop]
  apply QState.ext
  have h := FiniteSelectedReference.originalSubsetReadout_channel_ancilla q c hc hcR K r
    hX hqw hqX J A ρref.val
  exact h.symm
end Readout

section SelectedMacro
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

/-- One actual selected macro step propagates an embedded readout reference.
The completed readout embedding may be the composite of the new native
readout inclusion with the host's actual nearby lift. The only compatibility
premises are the two displayed occurrence-set containments. -/
theorem reference_of_selected_macro
    (p : Point bH R) (KH : Set NH) (q : Point b R) (K : Set N)
    {r micro : ℝ} (hr : 0<r) (hscale : 512*r≤R)
    (hmicro : 0<micro) (hmicroMax : micro≤r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : q.HasDataBuffer U (8*r))
    {c : ℝ} {hc : 0≤c} {hcR : c<R} (hcw : 2*r<c)
    (e : SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p (8*r) (by linarith) (by linarith)))
    (he : IsEmbedding e.map)
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H:=H) p)
      (TameSelectedNearbyChannel.Host (H:=H) p KH hr (by linarith)))
    (hΨ : TameSelectedNearbyChannel.MacroPreserves.{u,vH,wH,uA}
      (BallDataOn.ofFiniteState (R:=R) hU σ) KH (by linarith) p Ψ)
    (hcore : TameSelectedNearbyChannel.MacroCore.{u,vH,wH,uA} p KH Ψ)
    {B : Set (Completion bH (8*r))}
    (hBvisible : B⊆visibleRegion bH (8*r))
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆
      TameSelectedMacroRecovery.cut p (8*r) KH (3*r))
    (hB : InjOn (workingSource H p (8*r) (by linarith) (by linarith)).map B)
    (hBX : (workingSource H p (8*r) (by linarith) (by linarith)).map '' B ⊆ X₀)
    (hDB : e.map '' (original b c '' selectedDeepOriginal q.collar K (5*r)) ⊆ B)
    (hDcore : e.map '' (original b c '' selectedDeepOriginal q.collar K (5*r)) ⊆
      TameSelectedMacroRecovery.cut p (8*r) KH (-3*r))
    (hqw : InjOn (workingSource H q c hc hcR).map (selectedWitnessRegion b c K (2*r)))
    (hqX : (workingSource H q c hc hcR).map '' selectedWitnessRegion b c K (2*r) ⊆ X₀)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p))
    (hρ : ρ ∈ TameSelectedNearbyChannel.statesA (BallDataOn.ofFiniteState (R:=R) hU σ)
      KH hr (by linarith) (by linarith) p A)
    (ρref : QState (A × H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref = (H.restriction hX hU hXU).mapState σ)
    (hknown : (((workingSource H p (8*r) (by linarith) (by linarith)).restriction hBvisible).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ) =
      ((FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) (by linarith))
        hB hX hBX).ancilla A).mapState ρref) :
    ((SelectedSubsourceReadout.channel e
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b c K (2*r))).trans hW)).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) =
      ((FiniteSelectedReference.channel q c hc hcR K r hX hqw hqX).ancilla A).mapState ρref := by
  apply reference_of_preserved_core q e K hr hscale hmicro hmicroMax hK hbuffer hcw he
    hU hX hXU σ hdata hBvisible hW hB hBX hDB hqw hqX A
    (((fromOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ)
    ((Ψ.ancilla A).mapState ρ) ρref hmarginal (hΨ.2 A ρ hρ) ?_ hknown
  exact TameSelectedAnchoredCoreReadout.macroCore_restrict Ψ hcore hDcore A ρ
end SelectedMacro
end ExtendibilityPaper.TameSelectedReadoutReferencePropagation

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.pullback_toSource_ancilla_state,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.restriction_reference_of_pullback_reference,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.pullback_of_preserved_reference,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.originalSubset_channel,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.originalSubset_channel_ancilla_state,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.known_reference_on_visible_image,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.reference_of_preserved_core,
    ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.reference_of_selected_macro] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
