import ExtendibilityPaper.Geometry.OneDimensionalCircuit
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery
import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.MainScaleConstants

/-! # Larger microscopic recipes in physical dimension one

The actual point-recipe circuit grows an interval while keeping every
complete local reference inside the target BCDE support. Its quantum
realization therefore recovers the target's full-reference purification,
and consequently every correlated extension, using one physical channel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix

namespace ExtendibilityPaper.OneDimensionalRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
universe u
variable {H : AmbientSpinSystem.{0,u} (Ambient 1)}
variable {σ : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- The target reference is literally the global state's full BCDE marginal.
Only the original microscopic tests are used to construct its recovery. -/
theorem point_recipe_extendible
    (hmicro : 0 < micro) (hsmall : 4*micro ≤ r) (hthickness : micro ≤ a)
    (hσ : MicroExtendible H σ micro r)
    (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)
    (hp : Bornology.IsBounded p.configuration.support) :
    (p.configuration.ambientConfiguration H hp).Extendible H.siteBasis
      (σ.state (p.configuration.ambientConfiguration H hp).support) := by
  obtain ⟨C,hC,hprov⟩ := p.exists_microscopic_circuit hmicro hsmall hthickness
  exact GeometricCircuitRecovery.configuration_extendible_of_circuit
    (standardScheduledConfigurations 1 micro r) σ p.configuration hp hσ hC hprov

/-- The same original-scale physical channel recovers all correlated
extensions of the full target reference, with the spectator chosen later. -/
theorem point_recipe_exists_recovery
    (hmicro : 0 < micro) (hsmall : 4*micro ≤ r) (hthickness : micro ≤ a)
    (hσ : MicroExtendible H σ micro r)
    (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)
    (hp : Bornology.IsBounded p.configuration.support) :
    let q := p.configuration.ambientConfiguration H hp
    ∃ T : QChannel (Basis H.siteBasis q.input) (Basis H.siteBasis q.output),
      RecoveryFor (σ.state q.support) (q.inputReadout H.siteBasis) (q.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis q.support)),
        partialTraceLeft ρ.val = (σ.state q.support).val →
        (T.ancilla A).mapState (((q.inputReadout H.siteBasis).ancilla A).mapState ρ) =
          ((q.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T,hT⟩ := point_recipe_extendible hmicro hsmall hthickness hσ p hp
  exact ⟨T,hT,fun _ _ _ ρ hρ => hT.on_state ρ hρ⟩

/-- In dimension one there is no accumulated overlap loss: the target
thickness need only dominate the original microscopic thickness. Its length
and reference radius may be arbitrarily large. -/
theorem larger_micro (hmicro : 0 < micro) (hsmall : 4*micro ≤ r)
    (hthickness : micro ≤ a) (hσ : MicroExtendible H σ micro r) :
    MicroExtendible H σ a R := by
  intro cfg hcfg hbound
  simp only [standardScheduledConfigurations,↓reduceIte] at hcfg
  obtain ⟨p,rfl⟩ := hcfg
  exact point_recipe_extendible hmicro hsmall hthickness hσ p hbound

theorem common_microscopic_le_quarter : (MainScales.constants 1).microscopic ≤ 1/4 := by
  have hm : (1:ℝ) ≤ MainScales.colors 1 := by
    exact_mod_cast MainScales.colors_pos 1
  change 1/(294912*(MainScales.colors 1 : ℝ)^2) ≤ 1/4
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith [sq_nonneg ((MainScales.colors 1 : ℝ)-1)]

/-- The requested dimension-one branch of the larger-scale theorem, using
the common main microscopic constant. The threshold depends only on α,
and no compatibility or higher-dimensional recovery theorem is assumed. -/
theorem larger_micro_one_dimension {α : ℝ} (hα : 0 < α) :
    ∃ T : ℝ, 0 < T ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient 1)) (σ : GlobalState H.siteBasis)
        (micro r a R : ℝ),
        0 < micro → 0 < r → micro ≤ (MainScales.constants 1).microscopic*r →
        T*r ≤ R → α*R ≤ a → MicroExtendible H σ micro r → MicroExtendible H σ a R := by
  refine ⟨α⁻¹,inv_pos.mpr hα,?_⟩
  intro H σ micro r a R hmicro hr hsmall hR ha hσ
  have hmr : micro ≤ r/4 := hsmall.trans (by
    have h := mul_le_mul_of_nonneg_right common_microscopic_le_quarter hr.le
    nlinarith)
  have hrα : r ≤ α*R := by
    have h := mul_le_mul_of_nonneg_left hR hα.le
    rw [← mul_assoc,mul_inv_cancel₀ hα.ne',one_mul] at h
    exact h
  exact larger_micro hmicro (by linarith) (by linarith) hσ

end ExtendibilityPaper.OneDimensionalRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.OneDimensionalRecovery.point_recipe_extendible,
      ``ExtendibilityPaper.OneDimensionalRecovery.point_recipe_exists_recovery,
      ``ExtendibilityPaper.OneDimensionalRecovery.larger_micro,
      ``ExtendibilityPaper.OneDimensionalRecovery.common_microscopic_le_quarter,
      ``ExtendibilityPaper.OneDimensionalRecovery.larger_micro_one_dimension] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
