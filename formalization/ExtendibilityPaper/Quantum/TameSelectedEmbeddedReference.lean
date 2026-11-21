import ExtendibilityPaper.Quantum.TameSelectedAnchoredCorePreservation
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality
import ExtendibilityPaper.Quantum.FiniteEmbeddedReferenceWindow

/-! Finite physical reference densities in the actual common selected anchor core.
No reference extension outside its finite physical window is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedEmbeddedReference
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedMacroRecovery TameSelectedNearbyChannel ImmersedConstraints
open TameCoreReadout TameSelectedAnchoredChannel FiniteSystem TameSelectedAnchoredCoreReadout

private theorem cast_toSource
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q]
    {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)
    (V : Set P) (K : Set Q) (he : e.map '' V=K)
    (hi : InjOn t.map K) {U : Set E} (hU : Bornology.IsBounded U)
    (hKU : t.map '' K⊆U) (X : Operator (H.RegionBasis U hU)) :
    (QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) he)
      (e.basisEquiv V))).toLinearMap
      ((FiniteEmbeddedWitness.toSource s
        (FiniteEmbeddedSourceNaturality.source_injOn e V (he.symm ▸ hi)) hU
        (FiniteEmbeddedSourceNaturality.source_image_subset e V (he.symm ▸ hKU))).toLinearMap X) =
      (FiniteEmbeddedWitness.toSource t hi hU hKU).toLinearMap X := by
  subst K
  rw [←FiniteEmbeddedSourceNaturality.fromTarget_toSource e V hi hU hKU]
  exact e.toTarget_fromTarget V _

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p : Point b R} {hr : 0<r} {hw : 8*r<R} {K : Set N}
variable (a : Anchor p K hr hw)
variable (hi : InjOn (workingSource H p (8*r) (by linarith) hw).map (fixedCore a))
variable {X₀ : Set (Ambient d)} (hX : Bornology.IsBounded X₀)
variable (hcore : (workingSource H p (8*r) (by linarith) hw).map '' fixedCore a ⊆ X₀)

def coreReference (q : a.domain) :
    QChannel (H.RegionBasis X₀ hX) ((originalSource H q.val).RegionBasis (sourceCore a q)) :=
  FiniteEmbeddedWitness.toSource (originalSource H q.val)
    (FiniteEmbeddedSourceNaturality.source_injOn (originalAnchor a q) (sourceCore a q)
      ((originalAnchor_image a q).symm ▸ hi)) hX
    (FiniteEmbeddedSourceNaturality.source_image_subset (originalAnchor a q) (sourceCore a q)
      ((originalAnchor_image a q).symm ▸ hcore))

/-- Both the finite marginal and the fixed-core coordinates are literal physical
channels, before choosing a spectator or a state. -/
theorem coreCoordinates_reference (q : a.domain) (X : Operator (H.RegionBasis X₀ hX)) :
    (coreCoordinates a q).toLinearMap ((coreReference a hi hX hcore q).toLinearMap X) =
      (FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) hw)
        hi hX hcore).toLinearMap X :=
  cast_toSource (originalAnchor a q) (sourceCore a q) (fixedCore a)
    (originalAnchor_image a q) hi hX hcore X

theorem coreCoordinates_reference_ancilla_state (q : a.domain)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX)) :
    ((coreCoordinates a q).ancilla A).mapState
      (((coreReference a hi hX hcore q).ancilla A).mapState ρ) =
      ((FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) hw)
        hi hX hcore).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (coreCoordinates_reference a hi hX hcore q
    (Matrix.bipartiteBlock ρ.val i j)) x) y

theorem common_core_reference (q s : a.domain)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX)) :
    ((coreCoordinates a q).ancilla A).mapState
      (((coreReference a hi hX hcore q).ancilla A).mapState ρ) =
    ((coreCoordinates a s).ancilla A).mapState
      (((coreReference a hi hX hcore s).ancilla A).mapState ρ) := by
  rw [coreCoordinates_reference_ancilla_state,coreCoordinates_reference_ancilla_state]

variable (q : a.domain)
variable (hvis : InjOn (workingSource H q.val (8*r) (by linarith) hw).map (visibleRegion b (8*r)))
variable (hvisX : (workingSource H q.val (8*r) (by linarith) hw).map '' visibleRegion b (8*r) ⊆ X₀)

/-- The actual finite physical visible marginal, in original occurrence coordinates. -/
def reference : QChannel (H.RegionBasis X₀ hX) (OriginalBasis (H:=H) q.val) :=
  (toOriginal (8*r) (by linarith) hw q.val).comp
    (FiniteEmbeddedWitness.toSource (workingSource H q.val (8*r) (by linarith) hw) hvis hX hvisX)

theorem originalSubsetReadout_reference (X : Operator (H.RegionBasis X₀ hX)) :
    (originalSubsetReadout q.val (sourceCore a q)).toLinearMap
      ((reference a hX q hvis hvisX).toLinearMap X) =
      (coreReference a hi hX hcore q).toLinearMap X := by
  change (originalSubsetReadout q.val (sourceCore a q)).toLinearMap
    ((toOriginal (8*r) (by linarith) hw q.val).toLinearMap
      ((FiniteEmbeddedWitness.toSource (workingSource H q.val (8*r) (by linarith) hw) hvis hX hvisX).toLinearMap X)) = _
  rw [originalSubsetReadout_toOriginal,FiniteEmbeddedWitness.restriction_toSource_operator]
  exact FiniteEmbeddedSourceNaturality.fromTarget_toSource
    (originalEmbedding (H:=H) (8*r) (by linarith) hw q.val) (sourceCore a q)
    (hvis.mono (original_image_subset_visible (8*r) (sourceCore a q))) hX
    ((image_mono (original_image_subset_visible (8*r) (sourceCore a q))).trans hvisX) X

theorem coreReadout_reference (X : Operator (H.RegionBasis X₀ hX)) :
    (TameSelectedAnchoredCoreReadout.coreReadout a q).toLinearMap
      ((reference a hX q hvis hvisX).toLinearMap X) =
      (FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) hw)
        hi hX hcore).toLinearMap X := by
  change (coreCoordinates a q).toLinearMap
    ((originalSubsetReadout q.val (sourceCore a q)).toLinearMap _) = _
  rw [originalSubsetReadout_reference a hi hX hcore,coreCoordinates_reference]

theorem coreReadout_reference_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX)) :
    ((TameSelectedAnchoredCoreReadout.coreReadout a q).ancilla A).mapState
      (((reference a hX q hvis hvisX).ancilla A).mapState ρ) =
      ((FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) hw)
        hi hX hcore).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (coreReadout_reference a hi hX hcore q hvis hvisX
    (Matrix.bipartiteBlock ρ.val i j)) x) y

/-- A finite reference window supplies the actual selected positive witness. -/
theorem reference_mem
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (hXU : X₀⊆U)
    (σ : H.RegionState U hU)
    (hW : InjOn (workingSource H q.val (8*r) (by linarith) hw).map
      (selectedWitnessRegion b (8*r) K (2*r)))
    (hWX : (workingSource H q.val (8*r) (by linarith) hw).map ''
      selectedWitnessRegion b (8*r) K (2*r) ⊆ X₀)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ=(H.restriction hX hU hXU).mapState σ) :
    ((reference a hX q hvis hvisX).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ)
        (8*r) (by linarith) hw A K hr (by linarith) (by linarith) q.val := by
  unfold TameSelectedStateFamily.stateSetWithAncilla
  simp only [Set.mem_ofPred_eq,reference,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexWithAncilla
    (workingSource H q.val (8*r) (by linarith) hw) hW hU hX hXU hWX σ
    (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r)) (by linarith) A ρ hρ

include q hvis in
/-- Embedded visible coordinates force injectivity of the actual fixed core. -/
theorem fixedCore_injOn :
    InjOn (workingSource H p (8*r) (by linarith) hw).map (fixedCore a) := by
  intro z hz w hw' he
  rw [←originalAnchor_image (H:=H) a q] at hz hw'
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,hy,rfl⟩ := hw'
  have hxy : q.val.f.map x=q.val.f.map y :=
    ((originalAnchor (H:=H) a q).physical x).symm.trans
      (he.trans ((originalAnchor (H:=H) a q).physical y))
  have ho : original b (8*r) x=original b (8*r) y :=
    hvis (original_image_subset_visible (8*r) univ ⟨x,mem_univ x,rfl⟩) (original_image_subset_visible (8*r) univ ⟨y,mem_univ y,rfl⟩)
      (by simpa only [workingSource,Point.completedMap_original] using hxy)
  exact congrArg (originalAnchor (H:=H) a q).map ((original_injective b (8*r)) ho)

include q hvisX in
theorem fixedCore_image_subset :
    (workingSource H p (8*r) (by linarith) hw).map '' fixedCore a ⊆ X₀ := by
  rintro _ ⟨z,hz,rfl⟩
  rw [←originalAnchor_image (H:=H) a q] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  rw [(originalAnchor (H:=H) a q).physical]
  apply hvisX
  exact ⟨original b (8*r) x,original_image_subset_visible (8*r) univ ⟨x,mem_univ x,rfl⟩,q.val.completedMap_original (8*r) x⟩

/-- The selected anchored transport carries the same finite correlated physical
reference to itself in the target coordinates. Consistency is constructed from
that finite reference, while the actual macro supplies recovery. -/
theorem channel_reference
    (s : a.domain)
    (hsvis : InjOn (workingSource H s.val (8*r) (by linarith) hw).map (visibleRegion b (8*r)))
    (hsvisX : (workingSource H s.val (8*r) (by linarith) hw).map '' visibleRegion b (8*r) ⊆ X₀)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (hXU : X₀⊆U)
    (σ : H.RegionState U hU)
    (hWq : InjOn (workingSource H q.val (8*r) (by linarith) hw).map
      (selectedWitnessRegion b (8*r) K (2*r)))
    (hWqX : (workingSource H q.val (8*r) (by linarith) hw).map ''
      selectedWitnessRegion b (8*r) K (2*r) ⊆ X₀)
    (hWs : InjOn (workingSource H s.val (8*r) (by linarith) hw).map
      (selectedWitnessRegion b (8*r) K (2*r)))
    (hWsX : (workingSource H s.val (8*r) (by linarith) hw).map ''
      selectedWitnessRegion b (8*r) K (2*r) ⊆ X₀)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hmicroMax : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : s.val.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} q.val K Ψ)
    (hpres : MacroPreserves.{u,v,w,uA} (BallDataOn.ofFiniteState (R:=R) hU σ) K
      (by linarith : r≤R) q.val Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ=(H.restriction hX hU hXU).mapState σ) :
    ((a.channel q s Ψ).ancilla A).mapState
      (((reference a hX q hvis hvisX).ancilla A).mapState ρ) =
      ((reference a hX s hsvis hsvisX).ancilla A).mapState ρ := by
  let hi := fixedCore_injOn a q hvis
  let hcore := fixedCore_image_subset a q hvisX
  have hq := reference_mem a hX q hvis hvisX hU hXU σ hWq hWqX A ρ hρ
  have hs := reference_mem a hX s hsvis hsvisX hU hXU σ hWs hWsX A ρ hρ
  apply TameSelectedAnchoredCoreReadout.coreReadout_injOn a
    (BallDataOn.ofFiniteState (R:=R) hU σ) hscale hmicro hmicroMax hK hdata s hbuffer A
    ((a.channel_preserves _ (by linarith) q s Ψ hpres).2 A hq) hs
  rw [TameSelectedAnchoredCoreReadout.coreReadout_channel a q s Ψ hΨ]
  rw [coreReadout_reference_ancilla_state a hi hX hcore,
    coreReadout_reference_ancilla_state a hi hX hcore]
end ExtendibilityPaper.TameSelectedEmbeddedReference

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreCoordinates_reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreCoordinates_reference_ancilla_state,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.common_core_reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.originalSubsetReadout_reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReadout_reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReadout_reference_ancilla_state,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.reference_mem,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.fixedCore_injOn,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.fixedCore_image_subset,
    ``ExtendibilityPaper.TameSelectedEmbeddedReference.channel_reference] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
