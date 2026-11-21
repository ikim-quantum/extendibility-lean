import ExtendibilityPaper.Quantum.SourceGoodTripleReadout
import ExtendibilityPaper.Quantum.SourceFiniteRecoveryChannel

/-! # Recovery of the original configuration from two source readouts

Both readouts come from one channel into the original immersed host. The
channel retains the original window's joint collar density and satisfies the
selected constraints against the supplied larger-window state. Literal
readout recovery then supplies the two-copy criterion, using the canonical
purification of the smaller window internally.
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
variable {R r : ℝ} {fixedX : Set NX} {fixedL : Set NL} {fixedR : Set NR}
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (FX : Reference bX R fixedX) (pX : Region FX)
variable (FL : Reference bL R fixedL) (FR : Reference bR R fixedR)
variable (hr : 0<r) (hwide : 8*r<R) (hrR : r≤R)
variable {U V : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (EL : ReadoutGeometry H FX pX FL hr hwide V)
variable (ER : ReadoutGeometry H FX pX FR hr hwide V)
variable (hrecL : TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} FL
  (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR)
variable (hrecR : TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} FR
  (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR)
variable (p : Configuration H.Site)
variable (g : SourceFiniteRecovery.CopyGeometry H (originalSource H pX.val) p (H.regionSites V hV))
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
variable (hBX : PhysicalFixedCollar.physicalRegion FX⊆V)
variable (Λ : QChannel (H.RegionBasis V hV) (OriginalBasis (H:=H) pX.val))
variable (hmem : ∀(A : Type u) [Fintype A] [DecidableEq A]
  (ρphys : QState (A × H.RegionBasis V hV)),
  (QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ →
  ((Λ.ancilla A).mapState ρphys)∈TameSelectedNearbyChannel.statesA
    (BallDataOn.ofFiniteState (R:=R) hU σ) fixedX hr hwide hrR pX.val A)
variable (hfixed : ∀(A : Type u) [Fintype A] [DecidableEq A]
  (ρphys : QState (A × H.RegionBasis V hV)),
  (QChannel.traceLeft A _).mapState ρphys=(H.restriction hV hU hVU).mapState σ →
  ((PhysicalFixedCollarUniqueness.readout (H:=H) FX pX).ancilla A).mapState
    ((Λ.ancilla A).mapState ρphys)=
  ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys)

include hrecL hrecR hleft hright hmapL hmapR hmem hfixed in
/-- Actual shared-G and distinct-C occurrences, two literal readout recovery
theorems, and one constructed host channel prove extendibility of precisely
the original larger-window configuration density. -/
theorem extendible_of_host_channel :
    p.Extendible H.siteBasis
      (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ) := by
  apply g.extendible_of_window_readout_channel H (originalSource H pX.val) p
    (H.regionSites V hV) (H.regionSites U hU) hs (H.regionSites_mono hV hU hVU) σ
    ((SourceOriginalSubsourceReadout.hostChannel (H:=H) pX.val).comp Λ)
  · intro A _ _ ρphys hm
    have h := EL.copyReadout_eq hU σ hV hVU hrR hrecL hBX
      g.leftMap g.leftPhysical _ hleft g.left hmapL
      A ρphys hm ((Λ.ancilla A).mapState ρphys)
      (hmem A ρphys hm) (hfixed A ρphys hm)
    simpa only [SourceFiniteRecovery.CopyGeometry.leftReadout,
      QChannel.mapState_ancilla_comp] using h
  · intro A _ _ ρphys hm
    have h := ER.copyReadout_eq hU σ hV hVU hrR hrecR hBX
      g.rightMap g.rightPhysical _ hright g.right hmapR
      A ρphys hm ((Λ.ancilla A).mapState ρphys)
      (hmem A ρphys hm) (hfixed A ρphys hm)
    simpa only [SourceFiniteRecovery.CopyGeometry.rightReadout,
      QChannel.mapState_ancilla_comp] using h

include hrecL hrecR hleft hright hmapL hmapR hmem hfixed in
/-- The channel acts on the original recipe's BE and BC systems and recovers
its original BCDE reference, with no extension of the purifier to U. -/
theorem exists_recovery_of_host_channel :
    ∃Φ : QChannel (Basis H.siteBasis p.input) (Basis H.siteBasis p.output),
      RecoveryFor (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ)
        (p.inputReadout H.siteBasis) (p.outputReadout H.siteBasis) Φ :=
  extendible_of_host_channel H FX pX FL FR hr hwide hrR hU σ hV hVU
    EL ER hrecL hrecR p g hs hleft hright hmapL hmapR hBX Λ hmem hfixed

end ExtendibilityPaper.SourceGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SourceGoodTripleRecovery.extendible_of_host_channel,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.exists_recovery_of_host_channel] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
