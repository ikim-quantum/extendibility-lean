import ExtendibilityPaper.MainLargeSmoothFiniteCatalog
import ExtendibilityPaper.Quantum.FiniteConfigurationExteriorLaw

/-! # Catalog recovery with arbitrary exterior correlations

The common geometric guard and positive scale ceiling are chosen before
the microscopic scales, spin system and finite reference density. Each
literal recipe then has one recovery channel that works for every finite
set of exterior physical sites and every correlated spectator. Empty
catalogs are allowed, and every reference is the original configuration
marginal of the supplied finite density.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open MicroRecipe FiniteSystem
universe u uI uA
variable {d : ℕ} [NeZero d]
variable {ι : Type uI} [Fintype ι]
variable (F : ι → SmoothDiskEmbedding d) (i : ι → Fin d) (R a : ι → ℝ)
variable (htame : ∀j, (F j).IsTameBoundary (R j))
variable (hreach : ∀j, HasReach ((F j).equator (i j)) (R j))
variable (ha : ∀j, 0<a j) (haR : ∀j, a j≤R j/4)

include htame hreach ha haR in
/-- A common guard for the whole catalog, followed by one actual recovery
per recipe chosen before all exterior systems and spectator states. -/
theorem exists_catalog_recovery_guard_with_exterior :
    ∃G ε : ℝ, 0<G ∧ 0<ε ∧
      ∃hsupport : ∀j, ((F j).configuration (i j) (a j)).support⊆closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0<micro → micro≤(MainScales.constants d).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient d))
        (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
      ∀j,
        FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
          (((F j).configuration (i j) (a j)).ambientConfiguration H
            (hU.subset ((hsupport j).trans hguard)))
          (FiniteSource.reference hU σ ((F j).configuration (i j) (a j))
            ((hsupport j).trans hguard)) := by
  obtain ⟨G,ε,hG,hε,hsupport,hrecover⟩ :=
    exists_catalog_recovery_guard.{u,uI} F i R a htame hreach ha haR
  refine ⟨G,ε,hG,hε,hsupport,?_⟩
  intro r hr hscale micro hmicro hsmall H U hU hguard σ hσ j
  exact FiniteConfigurationExteriorRecovery.hasExteriorRecovery_of_extendible H.siteBasis _ _
    (hrecover r hr hscale micro hmicro hsmall H U hU hguard σ hσ j)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_catalog_recovery_guard_with_exterior
  unless (←getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
