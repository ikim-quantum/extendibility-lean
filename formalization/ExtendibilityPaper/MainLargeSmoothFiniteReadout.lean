import ExtendibilityPaper.MainLargeSmoothFiniteRecovery
import ExtendibilityPaper.Quantum.FiniteConfigurationExteriorLaw

/-! # Finite large smooth recovery with arbitrary exterior correlations

The geometric guard is chosen before either microscopic scale, the spin
system or the finite source density. One recovery channel then works for
all exterior regions and all spectators. Its reference is the unchanged
full configuration marginal of the supplied finite density.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open MicroRecipe FiniteSystem
universe u uA
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4)

include htame hΓ ha haR in
/-- The actual finite large-smooth theorem chooses one BE-to-BC recovery
before every exterior region, spectator and correlated joint state. -/
theorem exists_recovery_guard_with_exterior :
    ∃ G : ℝ, 0<G ∧ ∃ hsupport : (F.configuration i a).support⊆closedBall 0 G,
      ∀ (r : ℝ) (_hr : 0<r)
        (_hscale : r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)
        (micro : ℝ) (_hmicro : 0<micro)
        (_hsmall : micro≤(MainScales.constants d).microscopic*r)
        (H : AmbientSpinSystem.{0,u} (Ambient d))
        (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
        FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
          ((F.configuration i a).ambientConfiguration H (hU.subset (hsupport.trans hguard)))
          (FiniteSource.reference hU σ (F.configuration i a) (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrecover⟩ := F.exists_recovery_guard.{u} i htame hΓ ha haR
  refine ⟨G,hG,hsupport,?_⟩
  intro r hr hscale micro hmicro hsmall H U hU hguard σ hσ
  exact FiniteConfigurationExteriorRecovery.hasExteriorRecovery_of_extendible H.siteBasis _ _
    (hrecover r hr hscale micro hmicro hsmall H U hU hguard σ hσ)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_recovery_guard_with_exterior
  unless (←getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
