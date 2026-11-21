import ExtendibilityPaper.Quantum.SourceGoodTripleRecovery
import ExtendibilityPaper.Quantum.SourceGoodTripleCopyGeometry

/-! # Recovery from the actual two original-source embeddings

The copy geometry and its pointwise readout equations are constructed from
physical label coverage, agreement of the two original-source maps over G,
and their separation over C. The same host channel acts on the smaller joint
reference window, while the conclusion retains the supplied larger finite
state's exact configuration reference.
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
variable (hs : p.support⊆H.regionSites V hV)
variable (hleft : ∀i∈(H.regionSites V hV \ p.support) ∪ (p.B ∪ p.C),
  H.position i∈(originalSource H FL.base).map '' univ)
variable (hright : ∀i∈(H.regionSites V hV \ p.support) ∪ (p.C ∪ p.D),
  H.position i∈(originalSource H FR.base).map '' univ)
variable (hshared : ∀i∈H.regionSites V hV \ p.support, ∀xL:ML, ∀xR:MR,
  FL.base.f.map xL=H.position i → FR.base.f.map xR=H.position i →
  SelectedOriginalSubsource.originalMap EL.embedding xL=
    SelectedOriginalSubsource.originalMap ER.embedding xR)
variable (hseparate : ∀i∈p.C, ∀xL:ML, ∀xR:MR,
  FL.base.f.map xL=H.position i → FR.base.f.map xR=H.position i →
  SelectedOriginalSubsource.originalMap EL.embedding xL≠
    SelectedOriginalSubsource.originalMap ER.embedding xR)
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

include hrecL hrecR hleft hright hshared hseparate hmem hfixed in
/-- The two actual subsource embeddings construct all copied tensor factors
and yield extendibility of the unchanged original configuration reference. -/
theorem extendible_of_embedded_host_channel :
    p.Extendible H.siteBasis
      (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ) := by
  exact extendible_of_host_channel H FX pX FL FR hr hwide hrR hU σ hV hVU
    EL ER hrecL hrecR p
    (copyGeometry EL ER p (H.regionSites V hV) hleft hright hshared hseparate)
    hs hleft hright
    (copyGeometry_left_copy EL ER p (H.regionSites V hV) hleft hright hshared hseparate)
    (copyGeometry_right_copy EL ER p (H.regionSites V hV) hleft hright hshared hseparate)
    hBX Λ hmem hfixed

include hrecL hrecR hleft hright hshared hseparate hmem hfixed in
/-- One genuine BE-to-BC channel recovers exactly the supplied finite state's
configuration reference. No arbitrary copy geometry or map equation is supplied. -/
theorem exists_recovery_of_embedded_host_channel :
    ∃Φ : QChannel (Basis H.siteBasis p.input) (Basis H.siteBasis p.output),
      RecoveryFor (p.reference H.siteBasis (hs.trans (H.regionSites_mono hV hU hVU)) σ)
        (p.inputReadout H.siteBasis) (p.outputReadout H.siteBasis) Φ :=
  extendible_of_embedded_host_channel H FX pX FL FR hr hwide hrR hU σ hV hVU
    EL ER hrecL hrecR p hs hleft hright hshared hseparate hBX Λ hmem hfixed

end ExtendibilityPaper.SourceGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceGoodTripleRecovery.extendible_of_embedded_host_channel,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.exists_recovery_of_embedded_host_channel] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
