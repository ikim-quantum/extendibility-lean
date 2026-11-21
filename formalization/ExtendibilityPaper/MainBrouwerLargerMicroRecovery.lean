import ExtendibilityPaper.MainManuscriptLargeScale
import ExtendibilityPaper.MainBrouwerDefinitions
import ExtendibilityPaper.Geometry.HalfLipschitzPairBoundedness

/-!
# Larger microscopic recovery with the concrete Brouwer degree

These T10/T11 statements use the manuscript family defined by the analytic
integer Brouwer degree. The degree is constructed internally; callers supply
only the spin system, its original global state, the scales and microscopic
extendibility. All positive physical dimensions, including dimension one,
use the same microscopic constant as the smooth recovery theorems.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.BrouwerLargerMicroRecovery

open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe
open BrouwerFrontend FiniteSystem

universe u uA

section Direct

variable {n : ℕ} {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))}
  {g : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- T11: final thickness `a ≥ C * r` suffices for recovery of the full target
microscopic family, uniformly in the target radius `R`. -/
theorem larger_micro_of_thickness
    (hmicro : 0 < micro) (hr : 0 < r)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hlarge : MainLargerMicroScales.C (n + 1) * r ≤ a)
    (hglobal : BrouwerFrontend.MicroExtendible H g micro r) :
    BrouwerFrontend.MicroExtendible H g a R :=
  (BrouwerFrontend.microExtendible_iff H g a R).2
    (HalfLipschitzRecovery.larger_micro_of_thickness hmicro hr hsmall hlarge
      ((BrouwerFrontend.microExtendible_iff H g micro r).1 hglobal))

/-- For any positive target ratio `α`, a radius threshold of `C / α` suffices
whenever the target thickness is at least `α * R`. -/
theorem larger_micro_of_ratio {α : ℝ} (hα : 0 < α)
    (hmicro : 0 < micro) (hr : 0 < r)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hR : (MainLargerMicroScales.C (n + 1) / α) * r ≤ R) (ha : α * R ≤ a)
    (hglobal : BrouwerFrontend.MicroExtendible H g micro r) :
    BrouwerFrontend.MicroExtendible H g a R :=
  larger_micro_of_thickness hmicro hr hsmall
    (MainLargerMicroScales.thickness_bound_of_ratio hα hR ha) hglobal

/-- Recover the original full marginal of any manuscript hemisphere-pair recipe.
The pair itself supplies boundedness of the configuration. -/
theorem pair_extendible (p : HalfLipschitzPair n R)
    (hmicro : 0 < micro) (hr : 0 < r)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hlarge : MainLargerMicroScales.C (n + 1) * r ≤ a)
    (hglobal : BrouwerFrontend.MicroExtendible H g micro r) :
    let q := pairConfiguration p a
    let cfg := q.ambientConfiguration H (by
      simpa only [q, pairConfiguration, manuscriptPairConfiguration_eq]
        using p.configuration_isBounded a)
    cfg.Extendible H.siteBasis (g.state cfg.support) := by
  exact larger_micro_of_thickness hmicro hr hsmall hlarge hglobal
    (pairConfiguration p a) ⟨p, rfl⟩ _

/-- One CPTP channel recovers the recipe beside every finite correlated
spectator. Its reference is the original full configuration marginal. -/
theorem pair_exists_recovery (p : HalfLipschitzPair n R)
    (hmicro : 0 < micro) (hr : 0 < r)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hlarge : MainLargerMicroScales.C (n + 1) * r ≤ a)
    (hglobal : BrouwerFrontend.MicroExtendible H g micro r) :
    let q := pairConfiguration p a
    let cfg := q.ambientConfiguration H (by
      simpa only [q, pairConfiguration, manuscriptPairConfiguration_eq]
        using p.configuration_isBounded a)
    ∃ T : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (g.state cfg.support) (cfg.inputReadout H.siteBasis)
        (cfg.outputReadout H.siteBasis) T ∧
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis cfg.support)),
        Matrix.partialTraceLeft ρ.val = (g.state cfg.support).val →
        (T.ancilla A).mapState (((cfg.inputReadout H.siteBasis).ancilla A).mapState ρ) =
          ((cfg.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T, hT⟩ := pair_extendible p hmicro hr hsmall hlarge hglobal
  exact ⟨T, hT, fun _ _ _ ρ hρ => hT.on_state ρ hρ⟩

end Direct

/-- T11 with one positive dimension-only constant chosen before the system,
state, and all microscopic and target scales. -/
theorem larger_micro_thickness (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0 < micro → 0 < r →
        micro ≤ (MainScales.constants (n + 1)).microscopic * r → C * r ≤ a →
        BrouwerFrontend.MicroExtendible H g micro r →
        BrouwerFrontend.MicroExtendible H g a R := by
  refine ⟨MainLargerMicroScales.C (n + 1), MainLargerMicroScales.C_pos (n + 1), ?_⟩
  intro H g micro r a R hmicro hr hsmall hlarge hglobal
  exact larger_micro_of_thickness hmicro hr hsmall hlarge hglobal

/-- One dimension-only constant gives the target-radius threshold `C / α`
simultaneously for every positive thickness ratio `α`. -/
theorem larger_micro_ratio_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α →
      ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
        (micro r R : ℝ), 0 < micro → 0 < r →
        micro ≤ (MainScales.constants (n + 1)).microscopic * r → (C / α) * r ≤ R →
        BrouwerFrontend.MicroExtendible H g micro r →
        BrouwerFrontend.MicroExtendible H g (α * R) R := by
  refine ⟨MainLargerMicroScales.C (n + 1), MainLargerMicroScales.C_pos (n + 1), ?_⟩
  intro α hα H g micro r R hmicro hr hsmall hR hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR le_rfl hglobal

/-- T10 in every positive physical dimension, with the common microscopic
constant and target-radius threshold `T = C / α`. -/
theorem larger_micro_all_dimensions (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ T : ℝ, 0 < T ∧ T = MainLargerMicroScales.C (n + 1) / α ∧
      ∀ (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0 < micro → 0 < r →
        micro ≤ (MainScales.constants (n + 1)).microscopic * r →
        T * r ≤ R → α * R ≤ a →
        BrouwerFrontend.MicroExtendible H g micro r →
        BrouwerFrontend.MicroExtendible H g a R := by
  refine ⟨MainLargerMicroScales.C (n + 1) / α,
    MainLargerMicroScales.ratio_pos (n + 1) hα, rfl, ?_⟩
  intro H g micro r a R hmicro hr hsmall hR ha hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR ha hglobal

end ExtendibilityPaper.BrouwerLargerMicroRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.larger_micro_of_thickness,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.larger_micro_of_ratio,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.pair_extendible,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.pair_exists_recovery,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.larger_micro_thickness,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.larger_micro_ratio_bound,
      ``ExtendibilityPaper.BrouwerLargerMicroRecovery.larger_micro_all_dimensions] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
