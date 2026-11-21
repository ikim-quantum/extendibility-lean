import ExtendibilityPaper.Quantum.SourceFiniteRecovery

/-! # Recovery from one actual host channel on the reference window

The input channel is chosen before the spectator and its correlated state.
The proof internally purifies only the smaller window marginal of the
supplied density, applies the channel to obtain a positive host density,
and invokes the literal two-copy criterion. The shared physical region
remains W minus the configuration support, even when the data live on U.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry
open FiniteSystem FiniteLocalAxioms ImmersedConstraints
universe u v w
variable {F:Type u} [MetricSpace F] [ProperSpace F]
variable (Q:AmbientSpinSystem.{u,v} F)
variable {P:Type w} [TopologicalSpace P] [CompactSpace P] (s:Source Q P)
variable (p:Configuration Q.Site) (W U:Finset Q.Site)
variable (g:CopyGeometry Q s p W) (hs:p.support⊆W) (hWU:W⊆U)
variable (σU:QState (Basis Q.siteBasis U))
variable (Λ:QChannel (Basis Q.siteBasis W) s.FullBasis)
variable
  (hleft:∀(A:Type v) [Fintype A] [DecidableEq A]
    (ρphys:QState (A×Basis Q.siteBasis W)),
    (QChannel.traceLeft A (Basis Q.siteBasis W)).mapState ρphys=restrictState (H:=Q.siteBasis) hWU σU→
    ((g.leftReadout Q s p W).ancilla A).mapState ((Λ.ancilla A).mapState ρphys)=
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
  (hright:∀(A:Type v) [Fintype A] [DecidableEq A]
    (ρphys:QState (A×Basis Q.siteBasis W)),
    (QChannel.traceLeft A (Basis Q.siteBasis W)).mapState ρphys=restrictState (H:=Q.siteBasis) hWU σU→
    ((g.rightReadout Q s p W).ancilla A).mapState ((Λ.ancilla A).mapState ρphys)=
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys)

include hleft hright in
omit [ProperSpace F] in
/-- One channel with the two literal joint readouts proves extendibility of
exactly the original larger-window configuration density. The purifier and
positive host witness are constructed internally. -/
theorem extendible_of_window_readout_channel :
    p.Extendible Q.siteBasis (p.reference Q.siteBasis (hs.trans hWU) σU) := by
  let σW:=restrictState (H:=Q.siteBasis) hWU σU
  let ρphys:=σW.purification
  have hpure:LocalPurifiabilityEntropy.IsPure ρphys:=
    ⟨purificationVector (σW.positive.isHermitian.cfc Real.sqrt),rfl⟩
  have hm:(QChannel.traceLeft (Basis Q.siteBasis W) _).mapState ρphys=σW:=
    QState.ext (canonicalPurification_marginal σW)
  exact g.extendible_of_window_readouts Q s p W (Basis Q.siteBasis W) U hs hWU
    σU ρphys hpure (canonicalPurification_marginal σW)
    ((Λ.ancilla (Basis Q.siteBasis W)).mapState ρphys)
    (hleft _ ρphys hm) (hright _ ρphys hm)

include hleft hright in
omit [ProperSpace F] in
/-- The resulting BE-to-BC CPTP map recovers the unchanged reference of σU;
no supplied host density or extension of the window purifier to U is needed. -/
theorem exists_recovery_of_window_readout_channel :
    ∃Φ:QChannel (Basis Q.siteBasis p.input) (Basis Q.siteBasis p.output),
      RecoveryFor (p.reference Q.siteBasis (hs.trans hWU) σU)
        (p.inputReadout Q.siteBasis) (p.outputReadout Q.siteBasis) Φ :=
  extendible_of_window_readout_channel Q s p W U g hs hWU σU Λ hleft hright

end ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_window_readout_channel,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_window_readout_channel] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
