import ExtendibilityPaper.Quantum.SourceGoodTripleRecovery
import ExtendibilityPaper.Quantum.FiniteAnnulusReferenceWindow

/-! # Good-triple recovery from an actual buffered annulus path

A single channel is constructed by transporting the finite reference at the
embedded endpoint backward along the actual host path. Its positive selected
witness and whole joint fixed-collar equality are derived. The two readout
manifolds may differ from the host and from each other; all finite data and
the recovered original configuration density remain unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SourceGoodTripleRecovery
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem FiniteLocalAxioms
universe u vX wX vL wL vR wR
variable {d : ℕ} [NeZero d]
variable {MX : Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX : Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {ML : Type vL} [TopologicalSpace ML] [ChartedSpace (EuclideanHalfSpace d) ML]
variable {NL : Type wL} [TopologicalSpace NL] [ChartedSpace (Ambient (d-1)) NL]
variable [IsManifold (𝓡∂ d) ∞ ML] [IsManifold (𝓡 (d-1)) ∞ NL]
variable [CompactSpace ML] [T2Space ML]
variable {MR : Type vR} [TopologicalSpace MR] [ChartedSpace (EuclideanHalfSpace d) MR]
variable {NR : Type wR} [TopologicalSpace NR] [ChartedSpace (Ambient (d-1)) NR]
variable [IsManifold (𝓡∂ d) ∞ MR] [IsManifold (𝓡 (d-1)) ∞ NR]
variable [CompactSpace MR] [T2Space MR]
variable {bX : SmoothBoundary d MX NX} {bL : SmoothBoundary d ML NL}
variable {bR : SmoothBoundary d MR NR}
variable {R r micro : ℝ} {fixedX : Set NX} {fixedL : Set NL} {fixedR : Set NR}
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (FX : Reference bX R fixedX)
variable (FL : Reference bL R fixedL) (FR : Reference bR R fixedR)
variable (hr : 0<r)
variable {U V : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R)
variable (hdata : Geometry.MicroRecipe.Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
variable {pX qX : BufferedRegion FX (8*r) U} (γ : Path pX qX)
variable (hW : InjOn (workingSource H qX.val.val (8*r) (by positivity)
    (MainScales.constants_working_width_lt hr hscale)).map
  (selectedWitnessRegion bX (8*r) fixedX (2*r)))
variable (hWV : (workingSource H qX.val.val (8*r) (by positivity)
    (MainScales.constants_working_width_lt hr hscale)).map ''
  selectedWitnessRegion bX (8*r) fixedX (2*r)⊆V)
variable (EL : ReadoutGeometry H FX pX.val FL hr (MainScales.constants_working_width_lt hr hscale) V)
variable (ER : ReadoutGeometry H FX pX.val FR hr (MainScales.constants_working_width_lt hr hscale) V)
variable (hrecL : TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} FL
  (BallDataOn.ofFiniteState (R:=R) hU σ) hr (MainScales.constants_working_width_lt hr hscale)
    (MainScales.constants_reference_le_data hr hscale))
variable (hrecR : TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} FR
  (BallDataOn.ofFiniteState (R:=R) hU σ) hr (MainScales.constants_working_width_lt hr hscale)
    (MainScales.constants_reference_le_data hr hscale))
variable (p : Configuration H.Site)
variable (g : SourceFiniteRecovery.CopyGeometry H (originalSource H pX.val.val) p (H.regionSites V hV))
variable (hs : p.support⊆H.regionSites V hV)
variable (hleft : ∀i∈(H.regionSites V hV \ p.support) ∪ (p.B ∪ p.C),
  H.position i∈(originalSource H FL.base).map '' univ)
variable (hright : ∀i∈(H.regionSites V hV \ p.support) ∪ (p.C ∪ p.D),
  H.position i∈(originalSource H FR.base).map '' univ)
variable (hmapL : ∀(i : ↥((H.regionSites V hV \ p.support) ∪ (p.B ∪ p.C)))(x : ML),
  FL.base.f.map x=H.position i.val → SelectedOriginalSubsource.originalMap EL.embedding x=
    g.leftMap ⟨H.position i.val,g.left i.val i.property⟩)
variable (hmapR : ∀(i : ↥((H.regionSites V hV \ p.support) ∪ (p.C ∪ p.D)))(x : MR),
  FR.base.f.map x=H.position i.val → SelectedOriginalSubsource.originalMap ER.embedding x=
    g.rightMap ⟨H.position i.val,g.right i.val i.property⟩)

include hmicro hsmall hdata γ hW hWV hrecL hrecR hleft hright hmapL hmapR in
/-- The host state, its selected witness, its joint collar equation and the
window purification are all constructed internally. Only actual path,
readout recovery, and source-copy geometry are supplied. -/
theorem extendible_of_annulus_path :
    p.Extendible H.siteBasis
      (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ) := by
  let Λ := FiniteAnnulusReferenceWindow.channel.{u,vX,wX,u}
    FX hU σ hV hr hmicro hsmall hscale hdata γ hW hWV
  have hBX : PhysicalFixedCollar.physicalRegion FX⊆V :=
    PhysicalFixedCollarReference.physicalRegion_subset FX qX.val (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr hscale) r hWV
  apply extendible_of_host_channel H FX pX.val FL FR hr
    (MainScales.constants_working_width_lt hr hscale)
    (MainScales.constants_reference_le_data hr hscale)
    hU σ hV hVU EL ER hrecL hrecR p g hs hleft hright hmapL hmapR hBX Λ
  · intro A _ _ ρphys hm
    exact FiniteAnnulusReferenceWindow.channel_mem_stateSetWithAncilla
      FX hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρphys hm
  · intro A _ _ ρphys hm
    simpa only [PhysicalFixedCollarUniqueness.readout,QChannel.mapState_ancilla_comp] using
      FiniteAnnulusReferenceWindow.channel_physical_fixed_readout
        FX hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρphys hm

include hmicro hsmall hdata γ hW hWV hrecL hrecR hleft hright hmapL hmapR in
/-- An actual BE-to-BC channel recovers precisely the unchanged reference
of the original larger-domain state, using the smaller window only. -/
theorem exists_recovery_of_annulus_path :
    ∃Φ : QChannel (Basis H.siteBasis p.input) (Basis H.siteBasis p.output),
      RecoveryFor (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ)
        (p.inputReadout H.siteBasis) (p.outputReadout H.siteBasis) Φ :=
  extendible_of_annulus_path H FX FL FR hr hU σ hV hVU hmicro hsmall hscale hdata
    γ hW hWV EL ER hrecL hrecR p g hs hleft hright hmapL hmapR

end ExtendibilityPaper.SourceGoodTripleRecovery
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceGoodTripleRecovery.extendible_of_annulus_path,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.exists_recovery_of_annulus_path] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
