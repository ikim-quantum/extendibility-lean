import ExtendibilityPaper.MainLargeSmoothFiniteRecovery
import ExtendibilityPaper.MainRelativeFamilyGuard

/-! # One finite guard for a catalog of literal smooth recipes

Every individual recovery theorem is instantiated with its actual shape.
The common guard and positive scale ceiling are chosen before both
microscopic radii, the spin system and the finite density. An empty catalog
is allowed. All conclusions refer to the original full recipe marginals.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open MicroRecipe
universe u uI
variable {d : ℕ} [NeZero d]
variable {ι : Type uI} [Fintype ι]
variable (F : ι → SmoothDiskEmbedding d) (i : ι → Fin d) (R a : ι → ℝ)
variable (htame : ∀j, (F j).IsTameBoundary (R j))
variable (hreach : ∀j, HasReach ((F j).equator (i j)) (R j))
variable (ha : ∀j, 0<a j) (haR : ∀j, a j≤R j/4)

include htame hreach ha haR in
/-- T13 for the literal interior-based smooth recipes. Every conclusion
uses the supplied finite density, and the guard includes the complete
geometric supports even when some physical sites are absent. -/
theorem exists_catalog_recovery_guard :
    ∃G ε : ℝ, 0<G ∧ 0<ε ∧
      ∃hsupport : ∀j, ((F j).configuration (i j) (a j)).support⊆closedBall 0 G,
      ∀(r : ℝ) (_hr : 0<r), r≤ε →
      ∀(micro : ℝ), 0<micro → micro≤(MainScales.constants d).microscopic*r →
      ∀(H : AmbientSpinSystem.{0,u} (Ambient d))
        (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
      FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
      ∀j, (((F j).configuration (i j) (a j)).ambientConfiguration H
          (hU.subset ((hsupport j).trans hguard))).Extendible H.siteBasis
        (FiniteSource.reference hU σ ((F j).configuration (i j) (a j))
          ((hsupport j).trans hguard)) := by
  classical
  have hguards := fun j => (F j).exists_recovery_guard.{u} (i j) (htame j) (hreach j) (ha j) (haR j)
  choose radius hradius support recover using hguards
  let ceiling := fun j => (MainScales.constants d).macroscopic*regularCompatibleTameRadius d (a j)
  have hceiling : ∀j, 0<ceiling j := fun j =>
    mul_pos (MainScales.constants d).macroscopic_pos (regularCompatibleTameRadius_pos d (ha j))
  obtain ⟨G,ε,hG,hε,hbounds⟩ :=
    TameRelativeFiniteSource.exists_common_guard_bounds radius ceiling hceiling
  have hsupport : ∀j, ((F j).configuration (i j) (a j)).support⊆closedBall 0 G :=
    fun j => (support j).trans (closedBall_subset_closedBall (hbounds j).1)
  refine ⟨G,ε,hG,hε,hsupport,?_⟩
  intro r hr hscale micro hmicro hsmall H U hU hguard σ hσ j
  exact recover j r hr (hscale.trans (hbounds j).2) micro hmicro hsmall
    H U hU ((closedBall_subset_closedBall (hbounds j).1).trans hguard) σ hσ

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_catalog_recovery_guard
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
