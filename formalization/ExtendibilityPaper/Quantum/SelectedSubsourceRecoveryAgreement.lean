import ExtendibilityPaper.Quantum.FixedCollarRecovery
import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollarUniqueness
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource

/-! # Finite-window agreement from actual fixed-collar recovery

The selected subsource witness is pulled from the actual host witness. The
comparison witness is constructed from the smaller joint physical reference,
whose marginal is the restriction of the larger finite data state. Recovery
from the complete joint physical collar then gives equality on the whole
original subsource. No path, terminal circuit, or enlargement of the joint
reference window is an input to this adapter.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SelectedSubsourceRecoveryAgreement
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA z vX wX
variable {d:ℕ} [NeZero d]
variable {M:Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b:SmoothBoundary d M N} {R r:ℝ} {fixed:Set N}
variable {H:AmbientSpinSystem.{0,u} (Ambient d)} {U V:Set (Ambient d)}
variable (F:Reference b R fixed) (hU:Bornology.IsBounded U) (σ:H.RegionState U hU)
variable (hV:Bornology.IsBounded V) (hVU:V⊆U)
variable (hr:0<r) (hwide:8*r<R) (hrR:r≤R)
private theorem eight_nonneg {t:ℝ} (h:0<t) : 0≤8*t := by linarith
private theorem two_lt_eight {t:ℝ} (h:0<t) : 2*t<8*t := by linarith
variable (hrec:TameRelativeStateFamily.HasFixedCollarRecovery.{u,uA}
  F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR)
variable (hW:InjOn (workingSource H F.base (8*r) (eight_nonneg hr) hwide).map
  (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hWV:(workingSource H F.base (8*r) (eight_nonneg hr) hwide).map ''
  selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)
include hrec

/-- Both compared states have actual positive selected witnesses. The second
is derived from the given finite window, without a separate membership premise. -/
theorem state_eq_finite_reference
    (A:Type uA) [Fintype A] [DecidableEq A]
    (ρphys:QState (A×H.RegionBasis V hV))
    (hm:(QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ)
    (ρ:QState (A×OriginalBasis (H:=H) F.base))
    (hρ:ρ∈statesA (BallDataOn.ofFiniteState (R:=R) hU σ) fixed hr hwide hrR F.base A)
    (hfixed:((PhysicalFixedCollarUniqueness.readout (H:=H) F (Region.basePoint F)).ancilla A).mapState ρ=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F (Region.basePoint F)
          (8*r) (eight_nonneg hr) hwide r hWV)).ancilla A).mapState ρphys) :
    ρ=((FiniteSelectedReference.channel F.base (8*r) (eight_nonneg hr) hwide
      fixed r hV hW hWV).ancilla A).mapState ρphys := by
  apply hrec.readout_injOn F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR A hρ
  · exact FiniteSelectedReferenceWindow.channel_mem_stateSetWithAncilla
      F.base (8*r) (eight_nonneg hr) hwide fixed r hU hV hVU hW hWV σ
      hr hrR (two_lt_eight hr) A ρphys hm
  · apply (PhysicalFixedCollarUniqueness.readout_eq_iff F (Region.basePoint F) A _ _).mp
    rw [hfixed]
    unfold PhysicalFixedCollarUniqueness.readout
    rw [QChannel.mapState_ancilla_comp]
    exact (PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state
      F (Region.basePoint F) (8*r) (eight_nonneg hr) hwide r hV hW hWV A ρphys).symm

section Host
variable {P:Type z} [TopologicalSpace P] [CompactSpace P] {t:Source H P}
variable (e:SourceEmbedding (workingSource H F.base (8*r) (eight_nonneg hr) hwide) t)
variable (he:IsEmbedding e.map)

include he in
/-- A complete geometric embedding pulls the positive selected witness from
the host. Recovery then identifies its whole original readout. -/
theorem subsource_eq_finite_reference {J W:Set P}
    (hJW:J⊆W) (hJ:e.map '' visibleRegion b (8*r)⊆J)
    (hhost:e.map '' selectedWitnessRegion b (8*r) fixed (2*r)⊆W)
    (A:Type uA) [Fintype A] [DecidableEq A]
    (ρphys:QState (A×H.RegionBasis V hV))
    (hm:(QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ)
    (ρ:QState (A×t.RegionBasis J))
    (hρ:ρ∈(constraints t (BallDataOn.ofFiniteState (R:=R) hU σ) W r hrR).informationConvexWithAncilla A
      (t.regionSites_mono hJW))
    (hfixed:((PhysicalFixedCollarUniqueness.readout (H:=H) F (Region.basePoint F)).ancilla A).mapState
        (((SelectedSubsourceReadout.channel e hJ).ancilla A).mapState ρ)=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F (Region.basePoint F)
          (8*r) (eight_nonneg hr) hwide r hWV)).ancilla A).mapState ρphys) :
    ((SelectedSubsourceReadout.channel e hJ).ancilla A).mapState ρ=
      ((FiniteSelectedReference.channel F.base (8*r) (eight_nonneg hr) hwide
        fixed r hV hW hWV).ancilla A).mapState ρphys := by
  apply state_eq_finite_reference F hU σ hV hVU hr hwide hrR hrec hW hWV A ρphys hm _ _ hfixed
  exact SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla
    e fixed he (BallDataOn.ofFiniteState (R:=R) hU σ) hJ hJW hhost hr hrR
      (two_lt_eight hr) A ρ hρ
end Host

section OriginalHost
variable {MX:Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX:Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {bX:SmoothBoundary d MX NX} (pX:Point bX R) (fixedX:Set NX)
variable {c:ℝ} {hc:0≤c} {hcR:c<R} (hwX:2*r<c)
variable (e:SourceEmbedding (workingSource H F.base (8*r) (eight_nonneg hr) hwide)
  (workingSource H pX c hc hcR))
variable (he:IsEmbedding e.map)
variable (hvisible:e.map '' visibleRegion b (8*r)⊆visibleRegion bX c)
variable (hwitness:e.map '' selectedWitnessRegion b (8*r) fixed (2*r)⊆
  selectedWitnessRegion bX c fixedX (2*r))

include he hwitness in
/-- The same agreement in original X/Y occurrence coordinates. The positive
host state and its smaller joint reference are unchanged. -/
theorem original_subsource_eq_finite_reference
    (A:Type uA) [Fintype A] [DecidableEq A]
    (ρphys:QState (A×H.RegionBasis V hV))
    (hm:(QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ)
    (ρX:QState (A×OriginalBasis (H:=H) pX))
    (hρX:ρX∈TameSelectedStateFamily.stateSetWithAncilla
      (BallDataOn.ofFiniteState (R:=R) hU σ) c hc hcR A fixedX hr hrR hwX pX)
    (hfixed:((PhysicalFixedCollarUniqueness.readout (H:=H) F (Region.basePoint F)).ancilla A).mapState
        (((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX)=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F (Region.basePoint F)
          (8*r) (eight_nonneg hr) hwide r hWV)).ancilla A).mapState ρphys) :
    ((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX=
      ((FiniteSelectedReference.channel F.base (8*r) (eight_nonneg hr) hwide
        fixed r hV hW hWV).ancilla A).mapState ρphys := by
  have hh:=subsource_eq_finite_reference F hU σ hV hVU hr hwide hrR hrec hW hWV e he
    (visibleRegion_subset_selectedWitnessRegion bX c fixedX (2*r)) hvisible hwitness A ρphys hm
    (((fromOriginal c hc hcR pX).ancilla A).mapState ρX) hρX
    (by simpa only [SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] using hfixed)
  simpa only [SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] using hh
end OriginalHost
end ExtendibilityPaper.SelectedSubsourceRecoveryAgreement

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.subsource_eq_finite_reference,
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.original_subsource_eq_finite_reference] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
