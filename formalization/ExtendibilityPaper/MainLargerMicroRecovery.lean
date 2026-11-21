import ExtendibilityPaper.MainLargeSmoothExtendibility
import ExtendibilityPaper.MainLargerMicroScales
import ExtendibilityPaper.Quantum.OneDimensionalThicknessRecovery
import ExtendibilityPaper.Quantum.GeometricSourceMonotonicity

/-!
# Larger microscopic recipes for the original global state

One dimension-only thickness threshold works in every positive ambient
dimension. In higher dimensions the actual target recipe is dominated by
a constructed smooth embedded-disk recipe, whose recovery is already proved.
Geometric monotonicity transfers that recovery to the unchanged full target
marginal. The one-dimensional branch uses the actual point-recipe circuit.

The family here is exactly `standardScheduledConfigurations`, with interiors
defined by its concrete graph-lens recipes. No equivalence with a degree-based
definition or with every unstructured pair of hemisphere embeddings is claimed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ExtendibilityPaper.LargerMicroRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
universe u

section RawRecipe
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
  {g : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- A constructed smooth replacement recovers the literal original raw
recipe reference, for the complete concrete thickness window `a ≤ R/2`.
The target radius itself need not satisfy a further lower bound. -/
theorem raw_recipe_extendible
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : rawRecipeSmoothThreshold n
      (MainLargeSmoothScales.thicknessMultiplier (n+1))
      (MainLargeSmoothScales.reachMultiplier (n+1))*r≤a)
    (hglobal : MicroExtendible H g micro r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)
    (hp : Bornology.IsBounded p.configuration.support) :
    (p.configuration.ambientConfiguration H hp).Extendible H.siteBasis
      (g.state (p.configuration.ambientConfiguration H hp).support) := by
  obtain ⟨F,htame,hreach,hstrong,_hcore,_hsupport⟩ := p.exists_smooth_scale_reduction
    (MainLargeSmoothScales.thicknessMultiplier_pos (n+1))
    (MainLargeSmoothScales.reachMultiplier_pos (n+1)) hr hlarge
  apply hstrong.extendible_globalSource g hp
  exact F.configuration_extendible (Fin.last n) H g htame hreach hr hmicro
    hsmall le_rfl le_rfl hglobal

end RawRecipe

section PositiveDimension
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,u} (Ambient d)}
  {g : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- A final-thickness criterion valid in every positive physical dimension.
`C d` depends only on the dimension and is chosen before both microscopic
scales, the target recipe, the spin system and the global state. -/
theorem larger_micro_of_thickness
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hlarge : MainLargerMicroScales.C d*r≤a)
    (hglobal : MicroExtendible H g micro r) :
    MicroExtendible H g a R := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    cases n with
    | zero =>
      exact OneDimensionalRecovery.larger_micro_of_thickness hmicro hr hsmall
        (by simpa only [Nat.zero_add,MainLargerMicroScales.C_one,one_mul] using hlarge) hglobal
    | succ n =>
      intro q hq hbound
      have hdim : n+1+1≠1 := by omega
      simp only [standardScheduledConfigurations,ite_eq_right hdim] at hq
      obtain ⟨p,rfl⟩ := hq
      exact raw_recipe_extendible hmicro hr hsmall
        (by simpa only [MainLargerMicroScales.C_succ_succ] using hlarge) hglobal p hbound

/-- The same constant gives the uniform `C/α` target-radius criterion.
Only positivity of the prescribed thickness ratio is needed. -/
theorem larger_micro_of_ratio {α : ℝ} (hα : 0<α)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hR : (MainLargerMicroScales.C d/α)*r≤R) (ha : α*R≤a)
    (hglobal : MicroExtendible H g micro r) :
    MicroExtendible H g a R :=
  larger_micro_of_thickness hmicro hr hsmall
    (MainLargerMicroScales.thickness_bound_of_ratio hα hR ha) hglobal

/-- One recovery channel works for every later finite correlated spectator.
The target reference remains the original full configuration marginal. -/
theorem larger_recipe_exists_recovery
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hlarge : MainLargerMicroScales.C d*r≤a)
    (hglobal : MicroExtendible H g micro r)
    (q : Configuration (Ambient d)) (hq : q∈standardScheduledConfigurations d a R)
    (hbound : Bornology.IsBounded q.support) :
    let cfg := q.ambientConfiguration H hbound
    ∃ T : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (g.state cfg.support) (cfg.inputReadout H.siteBasis)
        (cfg.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis cfg.support)),
        Matrix.partialTraceLeft ρ.val = (g.state cfg.support).val →
        (T.ancilla A).mapState (((cfg.inputReadout H.siteBasis).ancilla A).mapState ρ) =
          ((cfg.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T,hT⟩ := larger_micro_of_thickness hmicro hr hsmall hlarge hglobal q hq hbound
  exact ⟨T,hT,fun _ _ _ ρ hρ => hT.on_state ρ hρ⟩

end PositiveDimension

/-- Uniform recovery formulated with constants before all systems, states,
scales and concrete target recipes. -/
def UniformLargerMicroRecovery (d : ℕ) (c C : ℝ) : Prop :=
  ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
    (micro r a R : ℝ), 0<micro → 0<r → micro≤c*r → C*r≤a →
      MicroExtendible H g micro r → MicroExtendible H g a R

theorem uniform_larger_micro_recovery (d : ℕ) [NeZero d] :
    UniformLargerMicroRecovery.{u} d (MainScales.constants d).microscopic
      (MainLargerMicroScales.C d) := by
  intro H g micro r a R hmicro hr hsmall hlarge hglobal
  exact larger_micro_of_thickness hmicro hr hsmall hlarge hglobal

/-- The positive-dimensional version uses the same common microscopic
constant as the smooth and annulus recovery theorems. -/
theorem exists_uniform_larger_micro_recovery (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0<C ∧
      UniformLargerMicroRecovery.{u} d (MainScales.constants d).microscopic C :=
  ⟨MainLargerMicroScales.C d,MainLargerMicroScales.C_pos d,
    uniform_larger_micro_recovery d⟩

/-- A uniform radius threshold for every prescribed positive thickness
ratio; the threshold is literally `C d / α`. -/
theorem larger_micro_all_dimensions (d : ℕ) [NeZero d] {α : ℝ} (hα : 0<α) :
    ∃ T : ℝ, 0<T ∧ T=MainLargerMicroScales.C d/α ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants d).microscopic*r →
        T*r≤R → α*R≤a → MicroExtendible H g micro r → MicroExtendible H g a R := by
  refine ⟨MainLargerMicroScales.C d/α,MainLargerMicroScales.ratio_pos d hα,rfl,?_⟩
  intro H g micro r a R hmicro hr hsmall hR ha hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR ha hglobal

/-- Explicit final-thickness form of the uniform theorem. The concrete
target family itself carries its allowed thickness window. -/
theorem larger_micro_thickness (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0<C ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants d).microscopic*r → C*r≤a →
        MicroExtendible H g micro r → MicroExtendible H g a R :=
  exists_uniform_larger_micro_recovery d

/-- The same dimension-only `C` works for every positive target ratio,
including arbitrarily thin ratios chosen after that constant. -/
theorem larger_micro_ratio_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0<C ∧ ∀ α : ℝ, 0<α →
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
        (micro r R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants d).microscopic*r → (C/α)*r≤R →
        MicroExtendible H g micro r → MicroExtendible H g (α*R) R := by
  refine ⟨MainLargerMicroScales.C d,MainLargerMicroScales.C_pos d,?_⟩
  intro α hα H g micro r R hmicro hr hsmall hR hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR le_rfl hglobal

/-- Both constants are chosen before any system or state; the microscopic
constant is fixed before the target thickness ratio as well. -/
theorem exists_larger_micro_constants (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0<c ∧ ∀ α : ℝ, 0<α →
      ∃ T : ℝ, 0<T ∧
        ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
          (micro r a R : ℝ), 0<micro → 0<r → micro≤c*r →
          T*r≤R → α*R≤a → MicroExtendible H g micro r → MicroExtendible H g a R := by
  refine ⟨(MainScales.constants d).microscopic,(MainScales.constants d).microscopic_pos,?_⟩
  intro α hα
  obtain ⟨T,hT,_hformula,hrecovery⟩ := larger_micro_all_dimensions.{u} d hα
  exact ⟨T,hT,hrecovery⟩

end ExtendibilityPaper.LargerMicroRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.LargerMicroRecovery.raw_recipe_extendible,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_micro_of_thickness,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_micro_of_ratio,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_recipe_exists_recovery,
      ``ExtendibilityPaper.LargerMicroRecovery.UniformLargerMicroRecovery,
      ``ExtendibilityPaper.LargerMicroRecovery.uniform_larger_micro_recovery,
      ``ExtendibilityPaper.LargerMicroRecovery.exists_uniform_larger_micro_recovery,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_micro_all_dimensions,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_micro_thickness,
      ``ExtendibilityPaper.LargerMicroRecovery.larger_micro_ratio_bound,
      ``ExtendibilityPaper.LargerMicroRecovery.exists_larger_micro_constants] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
