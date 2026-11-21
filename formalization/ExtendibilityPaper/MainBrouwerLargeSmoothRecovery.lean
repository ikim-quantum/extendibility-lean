import ExtendibilityPaper.MainBrouwerDefinitions

/-!
# Large smooth and finite-source recovery with actual Brouwer linking

T9 gives uniform recovery for large smooth recipes; T12 and T13 choose a finite
guard for one recipe or a finite catalog. Every configuration uses the constructed
integer Brouwer degree and its original full reference marginal. Guards precede
microscopic scales and quantum data, and recovery channels preserve correlations
with arbitrary finite exterior systems and spectators.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.BrouwerFrontend

open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe Set Metric

universe u uI uA

/-- Uniform recovery in physical dimension `n + 1`. Microscopic extendibility at
scales `micro ≤ c * r` recovers any smooth recipe of thickness `a ≥ A * r` whose
boundary and equator are tame at a common radius `R ≥ S * a`. -/
def UniformRecovery (n : ℕ) (c A S : ℝ) : Prop :=
  ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
    (micro r : ℝ), 0 < micro → 0 < r → micro ≤ c * r →
    MicroExtendible H g micro r →
    ∀ (F : SmoothDiskEmbedding (n + 1)) (i : Fin (n + 1)) (R : ℝ),
      F.IsTameBoundary R → HasReach (F.equator i) R →
    ∀ (a : ℝ), A * r ≤ a → S * a ≤ R →
      ((smoothConfiguration F i a).ambientConfiguration H
        (by rw [smoothConfiguration_eq]; exact F.configuration_isBounded i a)).Extendible
        H.siteBasis (g.state ((smoothConfiguration F i a).ambientConfiguration H
          (by rw [smoothConfiguration_eq]; exact F.configuration_isBounded i a)).support)

/-- T9 with the common microscopic constant and explicit dimension-only
thickness and reach multipliers. -/
theorem uniform_tame_smooth_recovery (n : ℕ) :
    UniformRecovery.{u} n (MainLargeSmoothScales.microscopic (n + 1))
      (MainLargeSmoothScales.thicknessMultiplier (n + 1))
      (MainLargeSmoothScales.reachMultiplier (n + 1)) :=
  ManuscriptLargeScale.uniform_tame_smooth_recovery n (degree n)

/-- T9: the three positive constants are chosen before the system, state,
microscopic scales, and smooth shape. -/
theorem exists_uniform_tame_smooth_recovery (n : ℕ) :
    ∃ c A S : ℝ, 0 < c ∧ 0 < A ∧ 0 < S ∧ UniformRecovery.{u} n c A S :=
  ⟨_, _, _, MainLargeSmoothScales.microscopic_pos (n + 1),
    MainLargeSmoothScales.thicknessMultiplier_pos (n + 1),
    MainLargeSmoothScales.reachMultiplier_pos (n + 1), uniform_tame_smooth_recovery n⟩

/-- T12: one geometric guard works for every later choice of microscopic scales
and finite source. Recovery uses the original full recipe marginal of `σ`. -/
theorem exists_recovery_guard {n : ℕ} (F : SmoothDiskEmbedding (n + 1))
    (i : Fin (n + 1)) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0 < a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n + 1) * a ≤ R) :
    ∃ G : ℝ, 0 < G ∧
      ∃ hsupport : (smoothConfiguration F i a).support ⊆ closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0 < r) (_hmicro : 0 < micro)
        (_hsmall : micro ≤ MainLargeSmoothScales.microscopic (n + 1) * r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n + 1) * r ≤ a)
        (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
        (U : Set (Ambient (n + 1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
        FiniteExtendible hU σ micro r →
        ((smoothConfiguration F i a).ambientConfiguration H
          (hU.subset (hsupport.trans hguard))).Extendible H.siteBasis
          (FiniteSource.reference hU σ (smoothConfiguration F i a)
            (hsupport.trans hguard)) := by
  obtain ⟨G, hG, hrec⟩ :=
    ManuscriptLargeScale.exists_manuscript_recovery_guard.{u} F i htame hΓ ha hreach
  exact ⟨G, hG, hrec (degree n)⟩

/-- The same finite guard yields one channel preserving every correlated
extension of the original recipe marginal, including finite exterior systems. -/
theorem exists_recovery_guard_with_exterior {n : ℕ} (F : SmoothDiskEmbedding (n + 1))
    (i : Fin (n + 1)) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (ha : 0 < a)
    (hreach : MainLargeSmoothScales.reachMultiplier (n + 1) * a ≤ R) :
    ∃ G : ℝ, 0 < G ∧
      ∃ hsupport : (smoothConfiguration F i a).support ⊆ closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0 < r) (_hmicro : 0 < micro)
        (_hsmall : micro ≤ MainLargeSmoothScales.microscopic (n + 1) * r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier (n + 1) * r ≤ a)
        (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
        (U : Set (Ambient (n + 1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
        FiniteExtendible hU σ micro r →
        FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u, 0, uA} H.siteBasis
          ((smoothConfiguration F i a).ambientConfiguration H
            (hU.subset (hsupport.trans hguard)))
          (FiniteSource.reference hU σ (smoothConfiguration F i a)
            (hsupport.trans hguard)) := by
  obtain ⟨G, hG, hrec⟩ :=
    ManuscriptLargeScale.exists_manuscript_recovery_guard_with_exterior.{u, uA}
      F i htame hΓ ha hreach
  exact ⟨G, hG, hrec (degree n)⟩

section Catalog

variable {n : ℕ} {ι : Type uI} [Fintype ι]
variable (F : ι → SmoothDiskEmbedding (n + 1)) (i : ι → Fin (n + 1)) (R a : ι → ℝ)
variable (htame : ∀ j, (F j).IsTameBoundary (R j))
variable (hreach : ∀ j, HasReach ((F j).equator (i j)) (R j))
variable (ha : ∀ j, 0 < a j) (haR : ∀ j, a j ≤ R j / 4)

include htame hreach ha haR in
/-- T13: one guard and one scale ceiling work for a finite catalog, including an
empty catalog. Both are chosen before the microscopic scales and quantum data. -/
theorem exists_catalog_recovery_guard :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧
      ∃ hsupport : ∀ j, (smoothConfiguration (F j) (i j) (a j)).support ⊆ closedBall 0 G,
      ∀ (r : ℝ) (_hr : 0 < r), r ≤ ε →
      ∀ (micro : ℝ), 0 < micro → micro ≤ (MainScales.constants (n + 1)).microscopic * r →
      ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
        (U : Set (Ambient (n + 1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
      FiniteExtendible hU σ micro r →
      ∀ j, ((smoothConfiguration (F j) (i j) (a j)).ambientConfiguration H
          (hU.subset ((hsupport j).trans hguard))).Extendible H.siteBasis
        (FiniteSource.reference hU σ (smoothConfiguration (F j) (i j) (a j))
          ((hsupport j).trans hguard)) := by
  obtain ⟨G, ε, hG, hε, hrec⟩ :=
    ManuscriptLargeScale.exists_catalog_recovery_guard.{u, uI} F i R a htame hreach ha haR
  exact ⟨G, ε, hG, hε, hrec (degree n)⟩

include htame hreach ha haR in
/-- Every member of the finite catalog has a recovery channel preserving all
finite exterior correlations, with the same guard and scale ceiling. -/
theorem exists_catalog_recovery_guard_with_exterior :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧
      ∃ hsupport : ∀ j, (smoothConfiguration (F j) (i j) (a j)).support ⊆ closedBall 0 G,
      ∀ (r : ℝ) (_hr : 0 < r), r ≤ ε →
      ∀ (micro : ℝ), 0 < micro → micro ≤ (MainScales.constants (n + 1)).microscopic * r →
      ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
        (U : Set (Ambient (n + 1))) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
      FiniteExtendible hU σ micro r →
      ∀ j, FiniteConfigurationExteriorRecovery.HasExteriorRecovery.{u, 0, uA} H.siteBasis
        ((smoothConfiguration (F j) (i j) (a j)).ambientConfiguration H
          (hU.subset ((hsupport j).trans hguard)))
        (FiniteSource.reference hU σ (smoothConfiguration (F j) (i j) (a j))
          ((hsupport j).trans hguard)) := by
  obtain ⟨G, ε, hG, hε, hrec⟩ :=
    ManuscriptLargeScale.exists_catalog_recovery_guard_with_exterior.{u, uI, uA}
      F i R a htame hreach ha haR
  exact ⟨G, ε, hG, hε, hrec (degree n)⟩

end Catalog

end ExtendibilityPaper.BrouwerFrontend

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BrouwerFrontend.UniformRecovery,
      ``ExtendibilityPaper.BrouwerFrontend.uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.BrouwerFrontend.exists_uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.BrouwerFrontend.exists_recovery_guard,
      ``ExtendibilityPaper.BrouwerFrontend.exists_recovery_guard_with_exterior,
      ``ExtendibilityPaper.BrouwerFrontend.exists_catalog_recovery_guard,
      ``ExtendibilityPaper.BrouwerFrontend.exists_catalog_recovery_guard_with_exterior] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
