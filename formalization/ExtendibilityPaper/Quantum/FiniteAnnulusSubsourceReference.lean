import ExtendibilityPaper.Quantum.FiniteAnnulusReferenceWindow
import ExtendibilityPaper.Quantum.FiniteAnnulusWindowAgreement
import ExtendibilityPaper.Quantum.CommonPhysicalFixedCollar
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource

/-!
# Actual subannulus agreement from the constructed immersed state

The immersed state is constructed from the smaller finite reference window.
Its positive selected witness and its physical fixed-collar equation are
conclusions of backward transport. A geometric inclusion with the same actual
host collar then determines the entire embedded subannulus reference.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FiniteAnnulusSubsourceReference
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open WorkingCollar TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (F : Reference b R fixed) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
private theorem eight_nonneg {t : ℝ} (h : 0<t) : 0≤8*t := by linarith
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))
variable {pX pY q : BufferedRegion F (8*r) U}
variable (γX : Path pX q) (γY : Path pY q)
variable (hqW : InjOn (workingSource H q.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hqWV : (workingSource H q.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)
variable (e : SourceEmbedding
  (workingSource H pY.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale))
  (workingSource H pX.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)))
variable (he : IsEmbedding e.map)
variable (hvisible : e.map '' visibleRegion b (8*r) ⊆ visibleRegion b (8*r))
variable (hwitness : e.map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆
  selectedWitnessRegion b (8*r) fixed (2*r))
variable (hcollar : PhysicalFixedCollarSubsource.hostCollar F pY.val e =
  original b (8*r) '' (Region.collar F pX.val).region)
variable (hYW : InjOn (workingSource H pY.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hYWV : (workingSource H pY.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)
variable {C : Geometry.Circuit (Completion b (8*r))}
variable (hC : C.Transforms (original b (8*r) '' (Region.collar F q.val).region) (visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H q.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale))
  (U:=U) (R:=R) (selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)

/-- The channel producing the actual visible immersed-host state is fixed
before choosing the finite spectator or the joint reference. -/
def hostChannel : QChannel (H.RegionBasis V hV)
    (VisibleBasis (H:=H) (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) pX.val.val) :=
  (fromOriginal (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) pX.val.val).comp
    (FiniteAnnulusReferenceWindow.channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γX hqW hqWV)

/-- The host's positive witness is derived from the finite terminal seed. -/
theorem hostChannel_mem
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((hostChannel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γX hqW hqWV).ancilla A).mapState ρ ∈
      (constraints (workingSource H pX.val.val (8*r) (eight_nonneg hr)
        (MainScales.constants_working_width_lt hr hscale)) (BallDataOn.ofFiniteState (R:=R) hU σ)
        (selectedWitnessRegion b (8*r) fixed (2*r)) r
        (MainScales.constants_reference_le_data hr hscale)).informationConvexWithAncilla A
        ((workingSource H pX.val.val (8*r) (eight_nonneg hr)
          (MainScales.constants_working_width_lt hr hscale)).regionSites_mono
          (visibleRegion_subset_selectedWitnessRegion b (8*r) fixed (2*r))) := by
  have hh := FiniteAnnulusReferenceWindow.channel_mem_stateSetWithAncilla
    F hU σ hV hVU hr hmicro hsmall hscale hdata γX hqW hqWV A ρ hm
  simpa only [hostChannel,QChannel.mapState_ancilla_comp,statesA,
    TameSelectedStateFamily.stateSetWithAncilla,TameSelectedStateFamily.rawStateSetWithAncilla,
    Set.mem_ofPred_eq] using hh

include he hwitness hcollar hC hp γY in
/-- Both quantum premises of subannulus comparison are now derived. The
actual constructed X state has a positive selected witness and the shared
joint collar reference; the remaining inputs are geometric and local data. -/
theorem subsource_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((SelectedSubsourceReadout.channel e hvisible).ancilla A).mapState
      (((hostChannel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γX hqW hqWV).ancilla A).mapState ρ) =
    ((FiniteSelectedReference.channel pY.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) fixed r hV hYW hYWV).ancilla A).mapState ρ := by
  apply FiniteAnnulusWindowAgreement.subsource_eq_finite_reference
    F hU σ hV hVU hr hmicro hsmall hscale hdata hC hp γY hYW hYWV e he
    (visibleRegion_subset_selectedWitnessRegion b (8*r) fixed (2*r))
    hvisible hwitness A ρ hm _
    (hostChannel_mem F hU σ hV hVU hr hmicro hsmall hscale hdata γX hqW hqWV A ρ hm)
  unfold PhysicalFixedCollarUniqueness.readout
  rw [QChannel.mapState_ancilla_comp]
  let i := CommonPhysicalFixedCollar.identityEmbedding
    (workingSource H pX.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale))
  have hi : i.map '' visibleRegion b (8*r) ⊆ visibleRegion b (8*r) := by
    rintro z ⟨x,hx,rfl⟩
    exact hx
  have hKi : PhysicalFixedCollarSubsource.hostCollar F pX.val i =
      original b (8*r) '' (Region.collar F pX.val).region := by
    simp [PhysicalFixedCollarSubsource.hostCollar,i,CommonPhysicalFixedCollar.identityEmbedding]
  have hBV := PhysicalFixedCollarReference.physicalRegion_subset F q.val (8*r)
    (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hqWV
  apply CommonPhysicalFixedCollar.transfer_readout F pX.val i F pY.val e hKi hcollar
    hV hBV hi hvisible A _ ρ
  simp only [hostChannel,QChannel.mapState_ancilla_comp]
  rw [CommonPhysicalFixedCollar.identity_channel_fromOriginal_ancilla_state]
  exact FiniteAnnulusReferenceWindow.channel_physical_fixed_readout
    F hU σ hV hVU hr hmicro hsmall hscale hdata γX hqW hqWV A ρ hm

include he hwitness hcollar hC hp γY in
/-- The same derived equality uses only the original Y-to-X inclusion.
Unused completion points need not embed into the original doubled source. -/
theorem original_subsource_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState
      (((FiniteAnnulusReferenceWindow.channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale
        hdata γX hqW hqWV).ancilla A).mapState ρ) =
    ((FiniteSelectedReference.channel pY.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) fixed r hV hYW hYWV).ancilla A).mapState ρ := by
  have hh := subsource_eq_finite_reference F hU σ hV hVU hr hmicro hsmall hscale hdata
    γX γY hqW hqWV e he hvisible hwitness hcollar hYW hYWV hC hp A ρ hm
  simpa only [hostChannel,QChannel.mapState_ancilla_comp,
    SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] using hh

end ExtendibilityPaper.FiniteAnnulusSubsourceReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteAnnulusSubsourceReference.hostChannel,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.hostChannel_mem,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.subsource_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.original_subsource_eq_finite_reference] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
