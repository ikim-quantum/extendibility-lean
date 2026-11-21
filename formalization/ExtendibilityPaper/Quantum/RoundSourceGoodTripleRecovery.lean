import ExtendibilityPaper.Quantum.RoundSourceGoodTripleGeometry
import ExtendibilityPaper.Quantum.RoundAnnulusSubsourceReference
import ExtendibilityPaper.Quantum.SourceOriginalSubsourceReadout
import ExtendibilityPaper.Quantum.GeometricGlobalSource

/-!
# Recovery using only the actual smooth host's protected occurrences

The finite-window purification and a single positive immersed host state are
constructed internally. Actual embedded subannuli determine its correlated
GBC and GCD readouts, giving recovery of the original configuration reference.
No identification of the whole smooth host with a provisional native double
is needed. Existence of the geometric data remains a separate obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric Matrix
open scoped Manifold ContDiff ComplexOrder

namespace ExtendibilityPaper.RoundSourceGoodTripleRecovery
open Geometry Geometry.RoundAnnulus Geometry.TameRelative WorkingCollar Geometry.MicroRecipe
open TameStateFamily ImmersedConstraints FiniteSystem FiniteLocalAxioms RoundGoodTripleGeometry
universe u uA
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))
variable (cfg : FiniteLocalAxioms.Configuration H.Site)
variable (g : RoundSourceGoodTripleGeometry.Data H center L R hR hL hr hscale U cfg)

/-- One physical channel constructs the original host state. It is chosen
before either readout, the spectator, or its correlated input density. -/
def channel : QChannel (RoundFiniteAnnulusReference.WindowBasis H center L)
    (originalSource H g.host.val.val).FullBasis :=
  (SourceOriginalSubsourceReadout.hostChannel (H:=H) g.host.val.val).comp
    (RoundFiniteAnnulusReference.channel.{u,uA} H center L R hR hL hr hscale hU σ
      hmicro hsmall g.terminal_buffer hdata g.host g.host_path)

/-- The first actual host readout retains the entire joint GBC reference. -/
theorem leftReadout_channel (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ((g.copies.leftReadout H (originalSource H g.host.val.val) cfg (windowSites H center L)).ancilla A).mapState
      (((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hdata cfg g).ancilla A).mapState ρ) =
      ((restriction (H:=H.siteBasis) (g.left_labels_subset H center L R hR hL hr hscale U cfg)).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp]
  apply SourceOriginalSubsourceReadout.copyReadout_eq_of_original_eq
    g.left.embedding g.left.visible (fixedOuter d) r isBounded_closedBall
    g.left.physical_injective g.left.physical_window
    g.copies.leftMap g.copies.leftPhysical _ g.left_labels g.copies.left g.left_copy A _ ρ
  exact RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference
    H center L R hR hL hr hscale hU σ hX0U hmicro hsmall g.terminal_buffer hdata
    g.host g.left.point g.host_path g.left.path g.left.embedding g.left.isEmbedding
    g.left.visible g.left.selected g.left.collar g.left.physical_injective g.left.physical_window A ρ hm

/-- The second actual host readout uses the same G factors and joint state. -/
theorem rightReadout_channel (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ((g.copies.rightReadout H (originalSource H g.host.val.val) cfg (windowSites H center L)).ancilla A).mapState
      (((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hdata cfg g).ancilla A).mapState ρ) =
      ((restriction (H:=H.siteBasis) (g.right_labels_subset H center L R hR hL hr hscale U cfg)).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp]
  apply SourceOriginalSubsourceReadout.copyReadout_eq_of_original_eq
    g.right.embedding g.right.visible (fixedOuter d) r isBounded_closedBall
    g.right.physical_injective g.right.physical_window
    g.copies.rightMap g.copies.rightPhysical _ g.right_labels g.copies.right g.right_copy A _ ρ
  exact RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference
    H center L R hR hL hr hscale hU σ hX0U hmicro hsmall g.terminal_buffer hdata
    g.host g.right.point g.host_path g.right.path g.right.embedding g.right.isEmbedding
    g.right.visible g.right.selected g.right.collar g.right.physical_injective g.right.physical_window A ρ hm

include hmicro hsmall hdata in
/-- All quantum witnesses are constructed from the supplied physical state;
the only remaining input beyond microscopic extendibility is actual geometry. -/
theorem extendible :
    cfg.Extendible H.siteBasis
      (cfg.reference H.siteBasis
        (g.support_subset.trans (H.regionSites_mono isBounded_closedBall hU hX0U)) σ) := by
  let σ₀ := (H.restriction isBounded_closedBall hU hX0U).mapState σ
  let ρ := σ₀.purification
  have hpure : LocalPurifiabilityEntropy.IsPure ρ :=
    ⟨purificationVector (σ₀.positive.isHermitian.cfc Real.sqrt),rfl⟩
  have hm : (QChannel.traceLeft (RoundFiniteAnnulusReference.WindowBasis H center L) _).mapState ρ = σ₀ :=
    QState.ext (canonicalPurification_marginal σ₀)
  apply g.copies.extendible_of_window_readouts H (originalSource H g.host.val.val)
    cfg (windowSites H center L) (RoundFiniteAnnulusReference.WindowBasis H center L)
    (H.regionSites U hU) g.support_subset (H.regionSites_mono isBounded_closedBall hU hX0U)
    σ ρ hpure (canonicalPurification_marginal σ₀)
    (((channel.{u,u} H center L R hR hL hr hscale hU σ hmicro hsmall hdata cfg g).ancilla _).mapState ρ)
  · exact leftReadout_channel H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata cfg g _ ρ hm
  · exact rightReadout_channel H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata cfg g _ ρ hm

include hmicro hsmall hdata in
/-- The channel recovers the exact original BE/BC configuration reference. -/
theorem exists_recovery :
    ∃ Φ : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (cfg.reference H.siteBasis
        (g.support_subset.trans (H.regionSites_mono isBounded_closedBall hU hX0U)) σ)
        (cfg.inputReadout H.siteBasis) (cfg.outputReadout H.siteBasis) Φ :=
  extendible H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata cfg g

end ExtendibilityPaper.RoundSourceGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundSourceGoodTripleRecovery.channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.leftReadout_channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.rightReadout_channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.extendible,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
