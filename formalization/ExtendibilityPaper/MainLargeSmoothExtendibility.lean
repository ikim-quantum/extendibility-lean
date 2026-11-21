import ExtendibilityPaper.MainLargeSmoothFiniteRecovery
import ExtendibilityPaper.MainLargeSmoothGlobalReduction

/-!
# Global extendibility of the native smooth embedded-disk recipe

The constants depend only on the positive ambient dimension.  The geometric
input is an actual smooth embedding of the closed disk, with tame boundary
and positive equator reach.  The recipe uses its literal physical interior
and the two closed hemisphere images.  No identification with a separate
degree or linking-number recipe is asserted here.

The finite guard and its recovery theorem are constructed by
`exists_recovery_guard`; this module applies them to the given global state.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace ExtendibilityPaper
open Geometry Geometry.MicroRecipe
universe u

namespace Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The native configuration has bounded full support for every thickness. -/
theorem configuration_isBounded (a : ℝ) :
    Bornology.IsBounded (F.configuration i a).support := by
  rw [F.configuration_support i a]
  exact (F.isCompact_image.isBounded.subset interior_subset).union
    F.isCompact_boundary.isBounded.thickening

/-- Microscopic extendibility gives recovery of the original global BCDE
reference for every sufficiently thick native smooth embedded-disk recipe.
The finite guard and recovery channel are derived, not additional inputs. -/
theorem configuration_extendible
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
    {R a r micro : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ MainLargeSmoothScales.microscopic d * r)
    (hthick : MainLargeSmoothScales.thicknessMultiplier d * r ≤ a)
    (hreach : MainLargeSmoothScales.reachMultiplier d * a ≤ R)
    (hglobal : MicroExtendible H g micro r) :
    ((F.configuration i a).ambientConfiguration H (F.configuration_isBounded i a)).Extendible
      H.siteBasis
      (g.state ((F.configuration i a).ambientConfiguration H
        (F.configuration_isBounded i a)).support) := by
  exact MainLargeSmoothGlobalReduction.extendible_of_finite_guard_at_scales
    (F.configuration i a) (F.configuration_isBounded i a) hr hmicro hsmall hthick hreach
    (fun ha haR => F.exists_recovery_guard i htame hΓ ha haR) H g hglobal

end Geometry.SmoothDiskEmbedding

namespace LargeSmoothRecovery

/-- The native closed-disk version of uniform large smooth recovery.  The
constants are quantified before all spin systems, states, scales and shapes.
The conclusion uses the original full configuration marginal of `g`. -/
def UniformNativeTameSmoothRecovery (d : ℕ) [NeZero d] (c A S : ℝ) : Prop :=
  ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
    (micro r : ℝ), 0 < micro → 0 < r → micro ≤ c * r →
      MicroExtendible H g micro r →
    ∀ (F : SmoothDiskEmbedding d) (i : Fin d) (R : ℝ),
      F.IsTameBoundary R → HasReach (F.equator i) R →
    ∀ (a : ℝ), A * r ≤ a → S * a ≤ R →
      ((F.configuration i a).ambientConfiguration H (F.configuration_isBounded i a)).Extendible
        H.siteBasis
        (g.state ((F.configuration i a).ambientConfiguration H
          (F.configuration_isBounded i a)).support)

/-- Actual recovery with one common dimension-only choice of constants. -/
theorem uniform_tame_smooth_recovery (d : ℕ) [NeZero d] :
    UniformNativeTameSmoothRecovery.{u} d
      (MainLargeSmoothScales.microscopic d)
      (MainLargeSmoothScales.thicknessMultiplier d)
      (MainLargeSmoothScales.reachMultiplier d) := by
  intro H g micro r hmicro hr hsmall hglobal F i R htame hΓ a hthick hreach
  exact F.configuration_extendible i H g htame hΓ hr hmicro hsmall hthick hreach hglobal

/-- The positive-dimensional indexing of the manuscript's theorem. -/
theorem uniform_tame_smooth_recovery_positive (n : ℕ) :
    UniformNativeTameSmoothRecovery.{u} (n + 1)
      (MainLargeSmoothScales.microscopic (n + 1))
      (MainLargeSmoothScales.thicknessMultiplier (n + 1))
      (MainLargeSmoothScales.reachMultiplier (n + 1)) :=
  uniform_tame_smooth_recovery (n + 1)

/-- All three constants are positive and are chosen before the global state
or the embedded shape. -/
theorem exists_uniform_tame_smooth_recovery (d : ℕ) [NeZero d] :
    ∃ c A S : ℝ, 0 < c ∧ 0 < A ∧ 0 < S ∧
      UniformNativeTameSmoothRecovery.{u} d c A S :=
  ⟨MainLargeSmoothScales.microscopic d, MainLargeSmoothScales.thicknessMultiplier d,
    MainLargeSmoothScales.reachMultiplier d, MainLargeSmoothScales.microscopic_pos d,
    MainLargeSmoothScales.thicknessMultiplier_pos d, MainLargeSmoothScales.reachMultiplier_pos d,
    uniform_tame_smooth_recovery d⟩

end LargeSmoothRecovery
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_isBounded,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_extendible,
      ``ExtendibilityPaper.LargeSmoothRecovery.UniformNativeTameSmoothRecovery,
      ``ExtendibilityPaper.LargeSmoothRecovery.uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.LargeSmoothRecovery.uniform_tame_smooth_recovery_positive,
      ``ExtendibilityPaper.LargeSmoothRecovery.exists_uniform_tame_smooth_recovery] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
