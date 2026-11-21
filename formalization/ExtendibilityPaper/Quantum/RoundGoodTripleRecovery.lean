import ExtendibilityPaper.Quantum.RoundGoodTripleGeometry
import ExtendibilityPaper.Quantum.RoundAnnulusSubsourceReference
import ExtendibilityPaper.Quantum.DoubledOriginalSubsourceReadout
import ExtendibilityPaper.Quantum.DoubledFiniteReferenceWindowRecovery

/-!
# Recovery from actual round good-triple geometry

The geometric input contains only actual paths, source maps, occurrences and
containments. The proof constructs the finite-window purification, the immersed
state and its doubled readouts, then obtains recovery for the unchanged
configuration reference of the larger supplied density. Existence of this
geometry for all smooth manuscript configurations is a separate obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric Matrix
open scoped Manifold ContDiff ComplexOrder
namespace ExtendibilityPaper.RoundGoodTripleRecovery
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
variable {D₁ D₂ seam : Set (Ambient d)} [CompactSpace D₁] [CompactSpace D₂]
variable (hseam : IsClosed seam) (hne : seam.Nonempty) (hseam₁ : seam⊆D₁) (hseam₂ : seam⊆D₂)
variable (hrel : IsOpen ((Subtype.val : ↥(D₁ ∩ D₂) → Ambient d) ⁻¹' seam))
local instance doubledCompact : CompactSpace (DoubledCompactSource.Source D₁ D₂ seam) :=
  DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
variable (cfg : FiniteLocalAxioms.Configuration H.Site)
variable (g : RoundGoodTripleGeometry.Data H center L R hR hL hr hscale U hseam hne hseam₁ hseam₂ hrel cfg)

/-- One actual channel constructs the doubled state before any external
system or correlated reference is supplied. Both copied marginals use it. -/
def channel : QChannel (RoundFiniteAnnulusReference.WindowBasis H center L)
    (DoubledOccurrenceReadout.source H hseam hne hseam₁ hseam₂ hrel).FullBasis :=
  (DoubledOriginalSubsourceReadout.pushChannel hseam hne hseam₁ hseam₂ hrel
    g.hostEmbedding g.host_surjective).comp
    (RoundFiniteAnnulusReference.channel.{u,uA} H center L R hR hL hr hscale hU σ
      hmicro hsmall g.terminal_buffer hdata g.host g.host_path)

/-- The full joint left copy is the literal original GBC marginal. -/
theorem leftReadout_channel (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    (((g.copies).leftReadout H hseam hne hseam₁ hseam₂ hrel cfg (windowSites H center L)).ancilla A).mapState
      (((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hdata
        hseam hne hseam₁ hseam₂ hrel cfg g).ancilla A).mapState ρ) =
      ((restriction (H:=H.siteBasis) (g.left_labels_subset H center L R hR hL hr hscale U
        hseam hne hseam₁ hseam₂ hrel cfg)).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp]
  apply DoubledOriginalSubsourceReadout.copyReadout_push_eq_of_original_eq
    g.left.embedding g.left.visible hseam hne hseam₁ hseam₂ hrel g.hostEmbedding g.host_surjective
    (fixedOuter d) r isBounded_closedBall g.left.physical_injective g.left.physical_window
    g.copies.leftMap g.copies.leftPhysical _ g.left_labels g.copies.left g.left_copy A _ ρ
  exact RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference
    H center L R hR hL hr hscale hU σ hX0U hmicro hsmall g.terminal_buffer hdata
    g.host g.left.point g.host_path g.left.path g.left.embedding g.left.isEmbedding
    g.left.visible g.left.selected g.left.collar g.left.physical_injective g.left.physical_window A ρ hm

/-- The right copy retains the same entire joint G spectator and physical CD. -/
theorem rightReadout_channel (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    (((g.copies).rightReadout H hseam hne hseam₁ hseam₂ hrel cfg (windowSites H center L)).ancilla A).mapState
      (((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hdata
        hseam hne hseam₁ hseam₂ hrel cfg g).ancilla A).mapState ρ) =
      ((restriction (H:=H.siteBasis) (g.right_labels_subset H center L R hR hL hr hscale U
        hseam hne hseam₁ hseam₂ hrel cfg)).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp]
  apply DoubledOriginalSubsourceReadout.copyReadout_push_eq_of_original_eq
    g.right.embedding g.right.visible hseam hne hseam₁ hseam₂ hrel g.hostEmbedding g.host_surjective
    (fixedOuter d) r isBounded_closedBall g.right.physical_injective g.right.physical_window
    g.copies.rightMap g.copies.rightPhysical _ g.right_labels g.copies.right g.right_copy A _ ρ
  exact RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference
    H center L R hR hL hr hscale hU σ hX0U hmicro hsmall g.terminal_buffer hdata
    g.host g.right.point g.host_path g.right.path g.right.embedding g.right.isEmbedding
    g.right.visible g.right.selected g.right.collar g.right.physical_injective g.right.physical_window A ρ hm

include hmicro hsmall hdata in
/-- Actual geometric good-triple data and local extendibility imply recovery
of the original configuration density. No purification, doubled state,
information-convex witness, or compatible quantum marginal is an input. -/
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
  apply DoubledFiniteReferenceWindowRecovery.extendible_of_readouts
    H hseam hne hseam₁ hseam₂ hrel cfg (windowSites H center L) (H.regionSites U hU)
    g.copies (RoundFiniteAnnulusReference.WindowBasis H center L) g.support_subset
    (H.regionSites_mono isBounded_closedBall hU hX0U) σ ρ hpure
    (canonicalPurification_marginal σ₀)
    (((channel.{u,u} H center L R hR hL hr hscale hU σ hmicro hsmall hdata
      hseam hne hseam₁ hseam₂ hrel cfg g).ancilla _).mapState ρ)
  · exact leftReadout_channel H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata
      hseam hne hseam₁ hseam₂ hrel cfg g _ ρ hm
  · exact rightReadout_channel H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata
      hseam hne hseam₁ hseam₂ hrel cfg g _ ρ hm

include hmicro hsmall hdata in
/-- The output is an actual CPTP map on the original configuration's BE and
BC systems, with the original larger-domain reference unchanged. -/
theorem exists_recovery :
    ∃ Φ : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (cfg.reference H.siteBasis
        (g.support_subset.trans (H.regionSites_mono isBounded_closedBall hU hX0U)) σ)
        (cfg.inputReadout H.siteBasis) (cfg.outputReadout H.siteBasis) Φ :=
  extendible H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hdata
    hseam hne hseam₁ hseam₂ hrel cfg g

end ExtendibilityPaper.RoundGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundGoodTripleRecovery.channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.leftReadout_channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.rightReadout_channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
