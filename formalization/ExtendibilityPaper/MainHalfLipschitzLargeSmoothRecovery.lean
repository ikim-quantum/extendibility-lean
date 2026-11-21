import ExtendibilityPaper.MainLargeSmoothExtendibility
import ExtendibilityPaper.MainLargeSmoothFiniteCatalogReadout
import ExtendibilityPaper.MainLargeSmoothFiniteReadout
import ExtendibilityPaper.Quantum.HalfLipschitzMicroHypothesis

/-! # Smooth recovery from arbitrary paired-hemisphere microscopic tests

The microscopic hypothesis now ranges over the two actual half-Lipschitz
hemispheres, with common rim and an embedded glued sphere. No auxiliary
chart or affine-fiber data are required. The enclosed interior is the
intrinsic bounded-component locus. Its equivalence with integer linking
degree is not asserted here. All finite references and guard quantifiers
are those of the constructed native recovery theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper
open Geometry Geometry.MicroRecipe Set Metric
universe u uA uI

namespace Geometry.MicroRecipe.FiniteSource
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
  {U : Set (Ambient (n+1))} {hU : Bornology.IsBounded U}
  {σ : H.RegionState U hU} {micro r : ℝ}

/-- Every scheduled finite-source test is one actual paired-hemisphere
test, with exactly the same geometric admission and full reference density. -/
theorem halfLipschitz_to_scheduled
    (h : IsExtendible hU σ (halfLipschitzConfigurations n micro r)) :
    IsExtendible hU σ (standardScheduledConfigurations (n+1) micro r) :=
  fun q hq hgeom => h q
    (standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r hq) hgeom

end Geometry.MicroRecipe.FiniteSource

namespace Geometry.SmoothDiskEmbedding
variable {n : ℕ} (F : SmoothDiskEmbedding (n+1)) (i : Fin (n+1))

/-- Global large-smooth recovery under the full paired-hemisphere hypothesis. -/
theorem configuration_extendible_of_halfLipschitz
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
    {R a r micro : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainLargeSmoothScales.microscopic (n+1)*r)
    (hthick : MainLargeSmoothScales.thicknessMultiplier (n+1)*r≤a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n+1)*a≤R)
    (hglobal : HalfLipschitzMicroExtendible H g micro r) :
    ((F.configuration i a).ambientConfiguration H (F.configuration_isBounded i a)).Extendible
      H.siteBasis (g.state ((F.configuration i a).ambientConfiguration H
        (F.configuration_isBounded i a)).support) :=
  F.configuration_extendible i H g htame hΓ hr hmicro hsmall hthick hreach hglobal.native

/-- One finite guard before both microscopic radii and all quantum data,
using the actual paired-hemisphere tests and dimension-only scale bounds. -/
theorem exists_halfLipschitz_recovery_guard {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0<a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n+1)*a≤R) :
    ∃ G : ℝ, 0<G ∧ ∃ hsupport : (F.configuration i a).support⊆closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0<r) (_hmicro : 0<micro)
        (_hsmall : micro≤MainLargeSmoothScales.microscopic (n+1)*r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n+1)*r≤a)
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (halfLipschitzConfigurations n micro r) →
        ((F.configuration i a).ambientConfiguration H
          (hU.subset (hsupport.trans hguard))).Extendible H.siteBasis
          (FiniteSource.reference hU σ (F.configuration i a) (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrec⟩ := F.exists_recovery_guard_at_scales i htame hΓ ha hreach
  refine ⟨G,hG,hsupport,?_⟩
  intro r micro hr hmicro hsmall hthick H U hU hguard σ hσ
  exact hrec r micro hr hmicro hsmall hthick H U hU hguard σ (Geometry.MicroRecipe.FiniteSource.halfLipschitz_to_scheduled hσ)

/-- The same guard supplies a channel before every exterior and spectator. -/
theorem exists_halfLipschitz_recovery_guard_with_exterior {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0<a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n+1)*a≤R) :
    ∃ G : ℝ, 0<G ∧ ∃ hsupport : (F.configuration i a).support⊆closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0<r) (_hmicro : 0<micro)
        (_hsmall : micro≤MainLargeSmoothScales.microscopic (n+1)*r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n+1)*r≤a)
        (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
        (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (halfLipschitzConfigurations n micro r) →
        FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u,0,uA} H.siteBasis
          ((F.configuration i a).ambientConfiguration H (hU.subset (hsupport.trans hguard)))
          (FiniteSource.reference hU σ (F.configuration i a) (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrec⟩ := F.exists_halfLipschitz_recovery_guard i htame hΓ ha hreach
  refine ⟨G,hG,hsupport,?_⟩
  intro r micro hr hmicro hsmall hthick H U hU hguard σ hσ
  exact FiniteConfigurationExteriorRecovery.hasExteriorRecovery_of_extendible H.siteBasis _ _
    (hrec r micro hr hmicro hsmall hthick H U hU hguard σ hσ)

end Geometry.SmoothDiskEmbedding

namespace HalfLipschitzLargeSmoothRecovery

/-- Constants precede all systems, states, microscopic radii and shapes. -/
def UniformRecovery (n : ℕ) (c A S : ℝ) : Prop :=
  ∀ (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
    (micro r : ℝ), 0<micro → 0<r → micro≤c*r →
      HalfLipschitzMicroExtendible H g micro r →
    ∀ (F : SmoothDiskEmbedding (n+1)) (i : Fin (n+1)) (R : ℝ),
      F.IsTameBoundary R → HasReach (F.equator i) R →
    ∀ (a : ℝ), A*r≤a → S*a≤R →
      ((F.configuration i a).ambientConfiguration H (F.configuration_isBounded i a)).Extendible
        H.siteBasis (g.state ((F.configuration i a).ambientConfiguration H
          (F.configuration_isBounded i a)).support)

theorem uniform_tame_smooth_recovery (n : ℕ) :
    UniformRecovery.{u} n (MainLargeSmoothScales.microscopic (n+1))
      (MainLargeSmoothScales.thicknessMultiplier (n+1))
      (MainLargeSmoothScales.reachMultiplier (n+1)) := by
  intro H g micro r hmicro hr hsmall hglobal F i R htame hΓ a hthick hreach
  exact F.configuration_extendible_of_halfLipschitz i H g htame hΓ hr hmicro hsmall
    hthick hreach hglobal

theorem exists_uniform_tame_smooth_recovery (n : ℕ) :
    ∃ c A S : ℝ, 0<c ∧ 0<A ∧ 0<S ∧ UniformRecovery.{u} n c A S :=
  ⟨_,_,_,MainLargeSmoothScales.microscopic_pos (n+1),
    MainLargeSmoothScales.thicknessMultiplier_pos (n+1),
    MainLargeSmoothScales.reachMultiplier_pos (n+1),uniform_tame_smooth_recovery n⟩

end HalfLipschitzLargeSmoothRecovery
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource.halfLipschitz_to_scheduled,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_extendible_of_halfLipschitz,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_halfLipschitz_recovery_guard,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_halfLipschitz_recovery_guard_with_exterior,
      ``ExtendibilityPaper.HalfLipschitzLargeSmoothRecovery.UniformRecovery,
      ``ExtendibilityPaper.HalfLipschitzLargeSmoothRecovery.uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.HalfLipschitzLargeSmoothRecovery.exists_uniform_tame_smooth_recovery] do
    unless (←getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
