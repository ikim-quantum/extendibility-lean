import ExtendibilityPaper.Quantum.SourceReadoutRecoveryAgreement
import ExtendibilityPaper.Quantum.CommonOriginalFixedCollar

/-! # Original-source readout geometry for a good triple

The two readout manifolds may differ from the host and from one another.
Only actual completed embeddings, witness inclusions and full closed-collar
occurrence identities are stored. Their quantum agreement is derived from
the common host state and the already proved readout recovery.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SourceGoodTripleRecovery
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem
universe u uA vX wX vY wY
variable {d : ℕ} [NeZero d]
variable {MX : Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX : Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {MY : Type vY} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY : Type wY} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [IsManifold (𝓡∂ d) ∞ MY] [IsManifold (𝓡 (d-1)) ∞ NY]
variable [CompactSpace MY] [T2Space MY]
variable {bX : SmoothBoundary d MX NX} {bY : SmoothBoundary d MY NY}
variable {R r : ℝ} {fixedX : Set NX} {fixedY : Set NY}
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (FX : Reference bX R fixedX) (pX : Region FX) (FY : Reference bY R fixedY)
variable (hr : 0<r) (hwide : 8*r<R) (V : Set (Ambient d))

/-- Source-level inputs only. No density, recovery channel, information
convex membership or quantum readout equality is stored here. -/
structure ReadoutGeometry where
  embedding : SourceEmbedding
    (workingSource H FY.base (8*r) (by positivity) hwide)
    (workingSource H pX.val (8*r) (by positivity) hwide)
  isEmbedding : IsEmbedding embedding.map
  visible : embedding.map '' visibleRegion bY (8*r)⊆visibleRegion bX (8*r)
  selected : embedding.map '' selectedWitnessRegion bY (8*r) fixedY (2*r)⊆
    selectedWitnessRegion bX (8*r) fixedX (2*r)
  collar : PhysicalFixedCollarSubsource.hostCollar FY (Region.basePoint FY) embedding=
    original bX (8*r) '' (Region.collar FX pX).region
  physical_injective : InjOn (workingSource H FY.base (8*r) (by positivity) hwide).map
    (selectedWitnessRegion bY (8*r) fixedY (2*r))
  physical_window : (workingSource H FY.base (8*r) (by positivity) hwide).map ''
    selectedWitnessRegion bY (8*r) fixedY (2*r)⊆V

namespace ReadoutGeometry
variable {H FX pX FY hr hwide V}
variable (E : ReadoutGeometry H FX pX FY hr hwide V)
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U) (hrR : r≤R)
variable (hrec : TameRelativeStateFamily.HasFixedCollarRecovery.{u,uA} FY
  (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR)
variable (hBX : PhysicalFixedCollar.physicalRegion FX⊆V)
variable {T : Set (Ambient d)} (j : T→MX)
variable (hj : ∀x, (originalSource H pX.val).map (j x)=x.val)
variable (labels : Finset H.Site)
variable (hlabels : ∀i∈labels, H.position i∈(originalSource H FY.base).map '' univ)
variable (hT : ∀i∈labels, H.position i∈T)
variable (hmap : ∀(i : labels)(x : MY), FY.base.f.map x=H.position i.val →
  SelectedOriginalSubsource.originalMap E.embedding x=j ⟨H.position i.val,hT i.val i.property⟩)

include hrec hmap in
/-- A single host collar equation determines this entire copied physical
readout, with every spectator correlation retained. -/
theorem copyReadout_eq (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ)
    (ρX : QState (A × OriginalBasis (H:=H) pX.val))
    (hρX : ρX∈TameSelectedNearbyChannel.statesA (BallDataOn.ofFiniteState (R:=R) hU σ)
      fixedX hr hwide hrR pX.val A)
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) FX pX).ancilla A).mapState ρX=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys) :
    ((SourceOccurrenceReadout.copyReadout H (originalSource H pX.val) j hj labels hT).ancilla A).mapState
      (((SourceOriginalSubsourceReadout.hostChannel (H:=H) pX.val).ancilla A).mapState ρX)=
      ((restriction (H:=H.siteBasis)
        (SourceOriginalSubsourceReadout.labels_subset_window fixedY r hV E.physical_window labels hlabels)).ancilla A).mapState ρphys := by
  apply SourceReadoutRecoveryAgreement.copyReadout_eq_finite_reference
    FY hU σ hV hVU hr hwide hrR hrec E.physical_injective E.physical_window
    pX.val fixedX (by linarith) E.embedding E.isEmbedding E.visible E.selected
    j hj labels hlabels hT hmap A ρphys hm ρX hρX
  exact CommonOriginalFixedCollar.transfer_readout FX pX FY hr hwide E.embedding
    E.visible E.collar hV hBX A ρX ρphys hfixed

end ReadoutGeometry
end ExtendibilityPaper.SourceGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SourceGoodTripleRecovery.ReadoutGeometry.copyReadout_eq
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
