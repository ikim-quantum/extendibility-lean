import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.Quantum.RoundGoodTripleRecovery

/-!
# Existing global states and geometric good-triple recovery

The microscopic axiom is applied to the supplied global state. Its actual
finite restriction provides the larger-window data, and consistency identifies
the resulting configuration reference with that same global state's original
finite marginal. The good-triple geometry remains an explicit input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.RoundGoodTripleGlobalRecovery
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe
open FiniteSystem FiniteLocalAxioms
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (ρ : GlobalState H.siteBasis)
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hρ : MicroExtendible H ρ micro r)
variable {D₁ D₂ seam : Set (Ambient d)} [CompactSpace D₁] [CompactSpace D₂]
variable (hseam : IsClosed seam) (hne : seam.Nonempty) (hseam₁ : seam⊆D₁) (hseam₂ : seam⊆D₂)
variable (hrel : IsOpen ((Subtype.val : ↥(D₁ ∩ D₂) → Ambient d) ⁻¹' seam))
variable (cfg : FiniteLocalAxioms.Configuration H.Site)
variable (g : RoundGoodTripleGeometry.Data H center L R hR hL hr hscale U
  hseam hne hseam₁ hseam₂ hrel cfg)

include hU hX0U hr hscale hmicro hsmall hρ g in
/-- Raw global microscopic extendibility supplies the finite local data;
recovery concerns exactly the original global-state configuration marginal. -/
theorem extendible : cfg.Extendible H.siteBasis (ρ.state cfg.support) := by
  have hfinite := GlobalSource.IsExtendible.finiteSource hρ hU
  have hdata := FiniteSource.IsExtendible.ofFiniteState hfinite R
  have h := RoundGoodTripleRecovery.extendible H center L R hR hL hr hscale
    hU (ρ.state (H.regionSites U hU)) hX0U hmicro hsmall hdata
    hseam hne hseam₁ hseam₂ hrel cfg g
  simpa only [FiniteLocalAxioms.Configuration.reference,ρ.consistent] using h

include hU hX0U hr hscale hmicro hsmall hρ g in
/-- An actual BE-to-BC channel recovers the same supplied global state's
full configuration reference. No finite-data axiom or quantum witness is supplied. -/
theorem exists_recovery :
    ∃ Φ : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (ρ.state cfg.support) (cfg.inputReadout H.siteBasis)
        (cfg.outputReadout H.siteBasis) Φ :=
  extendible H ρ center L R hR hL hr hscale hU hX0U hmicro hsmall hρ
    hseam hne hseam₁ hseam₂ hrel cfg g

end ExtendibilityPaper.RoundGoodTripleGlobalRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundGoodTripleGlobalRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleGlobalRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
