import ExtendibilityPaper.Quantum.GeometricFiniteSource
import ExtendibilityPaper.Quantum.RoundGoodTripleRecovery

/-!
# Finite-source microscopic extendibility and good-triple recovery

The supplied finite density provides its own admitted ball data. Recovery
therefore concerns its unchanged full configuration reference, without any
global state extension or separately supplied local-data axiom. The actual
good-triple geometry remains explicit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.RoundGoodTripleFiniteRecovery
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe
open FiniteSystem
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
variable {D₁ D₂ seam : Set (Ambient d)} [CompactSpace D₁] [CompactSpace D₂]
variable (hseam : IsClosed seam) (hne : seam.Nonempty) (hseam₁ : seam⊆D₁) (hseam₂ : seam⊆D₂)
variable (hrel : IsOpen ((Subtype.val : ↥(D₁ ∩ D₂) → Ambient d) ⁻¹' seam))
variable (cfg : FiniteLocalAxioms.Configuration H.Site)
variable (g : RoundGoodTripleGeometry.Data H center L R hR hL hr hscale U
  hseam hne hseam₁ hseam₂ hrel cfg)

include hmicro hsmall hσ in
/-- Raw finite-source microscopic extendibility recovers the original
configuration marginal of exactly the supplied finite density. -/
theorem extendible :
    cfg.Extendible H.siteBasis
      (cfg.reference H.siteBasis
        (g.support_subset.trans (H.regionSites_mono isBounded_closedBall hU hX0U)) σ) :=
  RoundGoodTripleRecovery.extendible H center L R hR hL hr hscale hU σ hX0U
    hmicro hsmall (FiniteSource.IsExtendible.ofFiniteState hσ R)
    hseam hne hseam₁ hseam₂ hrel cfg g

include hmicro hsmall hσ in
/-- The actual recovery channel tests the unchanged finite BCDE reference.
No global extension, purification or doubled witness is an input. -/
theorem exists_recovery :
    ∃ Φ : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (cfg.reference H.siteBasis
        (g.support_subset.trans (H.regionSites_mono isBounded_closedBall hU hX0U)) σ)
        (cfg.inputReadout H.siteBasis) (cfg.outputReadout H.siteBasis) Φ :=
  extendible H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hσ
    hseam hne hseam₁ hseam₂ hrel cfg g

end ExtendibilityPaper.RoundGoodTripleFiniteRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundGoodTripleFiniteRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleFiniteRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
