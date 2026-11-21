import ExtendibilityPaper.MainLargeSmoothExtendibility
import ExtendibilityPaper.MainLargerMicroScales
import ExtendibilityPaper.Geometry.HalfLipschitzPairSmoothReplacement
import ExtendibilityPaper.Geometry.HalfLipschitzPairBounds
import ExtendibilityPaper.Quantum.HalfLipschitzMicroHypothesis
import ExtendibilityPaper.Quantum.HalfLipschitzPairOneDimensionalRecovery
import ExtendibilityPaper.Quantum.GeometricSourceMonotonicity
import ExtendibilityPaper.Quantum.EmptyCoreRecovery

/-! # Uniform recovery for the full half-Lipschitz hemisphere family

The original sphere maps satisfy exactly the half-Lipschitz deviation,
common rim and embedding hypotheses. The enclosed interior is the intrinsic
bounded complementary component. The recovered state is its original full
configuration marginal. No chart, affine fibers, graph order, replacement
disk, channel or target-radius containment is supplied as an extra premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ExtendibilityPaper.HalfLipschitzRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
universe u
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
  {g : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- The actual arbitrary pair supplies the smooth replacement directly.
The narrower scheduled hypothesis already suffices for this conclusion. -/
theorem pair_extendible_of_thickness_window
    (p : HalfLipschitzPair n R) (hp : Bornology.IsBounded (p.configuration a).support)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (haR : a≤R/2)
    (hlarge : rawRecipeSmoothThreshold n
      (MainLargeSmoothScales.thicknessMultiplier (n+1))
      (MainLargeSmoothScales.reachMultiplier (n+1))*r≤a)
    (hglobal : MicroExtendible H g micro r) :
    ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (g.state ((p.configuration a).ambientConfiguration H hp).support) := by
  obtain ⟨F,htame,hreach,hstrong⟩ := p.exists_smooth_scale_reduction
    (MainLargeSmoothScales.thicknessMultiplier_pos (n+1))
    (MainLargeSmoothScales.reachMultiplier_pos (n+1)) hr haR hlarge
  apply hstrong.extendible_globalSource g hp
  exact F.configuration_extendible (Fin.last n) H g htame hreach hr hmicro
    hsmall le_rfl le_rfl hglobal

/-- No upper bound on the target thickness is needed. When it exceeds
R/2, a common rim point covers the enclosed interior and the core is empty. -/
theorem pair_extendible_positive [NeZero n]
    (p : HalfLipschitzPair n R) (hp : Bornology.IsBounded (p.configuration a).support)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : MainLargerMicroScales.C (n+1)*r≤a)
    (hglobal : MicroExtendible H g micro r) :
    ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (g.state ((p.configuration a).ambientConfiguration H hp).support) := by
  by_cases haR : a≤R/2
  · apply pair_extendible_of_thickness_window p hp hmicro hr hsmall haR
    · simpa only [MainLargerMicroScales.C_succ (NeZero.ne n)] using hlarge
    · exact hglobal
  · obtain ⟨x₀,hx₀⟩ := exists_norm_eq (E:=Ambient n) (show (0:ℝ)≤1 by norm_num)
    exact (p.configuration a).extendible_global_of_C_eq_empty H hp
      (p.configuration_C_eq_empty x₀ hx₀ (lt_of_not_ge haR)) g

/-- All positive physical dimensions, including pairs of arbitrarily
separated endpoints in physical dimension one. -/
theorem pair_extendible
    (p : HalfLipschitzPair n R) (hp : Bornology.IsBounded (p.configuration a).support)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : MainLargerMicroScales.C (n+1)*r≤a)
    (hglobal : MicroExtendible H g micro r) :
    ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (g.state ((p.configuration a).ambientConfiguration H hp).support) := by
  cases n with
  | zero =>
    exact HalfLipschitzPairOneDimensionalRecovery.pair_extendible p hmicro hr hsmall
      (by simpa only [Nat.zero_add,MainLargerMicroScales.C_one,one_mul] using hlarge)
      hglobal hp
  | succ n => exact pair_extendible_positive p hp hmicro hr hsmall hlarge hglobal

/-- The original concrete microscopic tests suffice to recover every
larger arbitrary paired-sphere recipe at the dimension-only thickness bound. -/
theorem larger_pairs_of_thickness
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : MainLargerMicroScales.C (n+1)*r≤a)
    (hglobal : MicroExtendible H g micro r) :
    HalfLipschitzMicroExtendible H g a R := by
  intro q hq hbound
  obtain ⟨p,rfl⟩ := hq
  exact pair_extendible p hbound hmicro hr hsmall hlarge hglobal

/-- Uniform recovery within the full paired-hemisphere family. -/
theorem larger_micro_of_thickness
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : MainLargerMicroScales.C (n+1)*r≤a)
    (hglobal : HalfLipschitzMicroExtendible H g micro r) :
    HalfLipschitzMicroExtendible H g a R :=
  larger_pairs_of_thickness hmicro hr hsmall hlarge hglobal.native

theorem larger_micro_of_ratio {α : ℝ} (hα : 0<α)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hR : (MainLargerMicroScales.C (n+1)/α)*r≤R) (ha : α*R≤a)
    (hglobal : HalfLipschitzMicroExtendible H g micro r) :
    HalfLipschitzMicroExtendible H g a R :=
  larger_micro_of_thickness hmicro hr hsmall
    (MainLargerMicroScales.thickness_bound_of_ratio hα hR ha) hglobal

/-- One physical recovery channel is fixed before all correlated spectators. -/
theorem pair_exists_recovery
    (p : HalfLipschitzPair n R) (hp : Bornology.IsBounded (p.configuration a).support)
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants (n+1)).microscopic*r)
    (hlarge : MainLargerMicroScales.C (n+1)*r≤a)
    (hglobal : HalfLipschitzMicroExtendible H g micro r) :
    let q := (p.configuration a).ambientConfiguration H hp
    ∃T : QChannel (Basis H.siteBasis q.input) (Basis H.siteBasis q.output),
      RecoveryFor (g.state q.support) (q.inputReadout H.siteBasis) (q.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis q.support)),
        Matrix.partialTraceLeft ρ.val=(g.state q.support).val →
        (T.ancilla A).mapState (((q.inputReadout H.siteBasis).ancilla A).mapState ρ)=
          ((q.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T,hT⟩ := pair_extendible p hp hmicro hr hsmall hlarge hglobal.native
  exact ⟨T,hT,fun _ _ _ ρ hρ => hT.on_state ρ hρ⟩

/-- Dimension-only constants precede the system, state, all scales and
the full family of target hemisphere embeddings. -/
theorem larger_micro_thickness (n : ℕ) :
    ∃C : ℝ, 0<C ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r → C*r≤a →
        HalfLipschitzMicroExtendible H g micro r → HalfLipschitzMicroExtendible H g a R := by
  refine ⟨MainLargerMicroScales.C (n+1),MainLargerMicroScales.C_pos (n+1),?_⟩
  intro H g micro r a R hmicro hr hsmall hlarge hglobal
  exact larger_micro_of_thickness hmicro hr hsmall hlarge hglobal

/-- One `C` works for every positive target ratio chosen afterward. -/
theorem larger_micro_ratio_bound (n : ℕ) :
    ∃C : ℝ, 0<C ∧ ∀α : ℝ, 0<α →
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r → (C/α)*r≤R →
        HalfLipschitzMicroExtendible H g micro r → HalfLipschitzMicroExtendible H g (α*R) R := by
  refine ⟨MainLargerMicroScales.C (n+1),MainLargerMicroScales.C_pos (n+1),?_⟩
  intro α hα H g micro r R hmicro hr hsmall hR hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR le_rfl hglobal

theorem larger_micro_all_dimensions (n : ℕ) {α : ℝ} (hα : 0<α) :
    ∃T : ℝ, 0<T ∧ T=MainLargerMicroScales.C (n+1)/α ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (g : GlobalState H.siteBasis)
        (micro r a R : ℝ), 0<micro → 0<r →
        micro≤(MainScales.constants (n+1)).microscopic*r →
        T*r≤R → α*R≤a →
        HalfLipschitzMicroExtendible H g micro r → HalfLipschitzMicroExtendible H g a R := by
  refine ⟨MainLargerMicroScales.C (n+1)/α,MainLargerMicroScales.ratio_pos (n+1) hα,rfl,?_⟩
  intro H g micro r a R hmicro hr hsmall hR ha hglobal
  exact larger_micro_of_ratio hα hmicro hr hsmall hR ha hglobal

end ExtendibilityPaper.HalfLipschitzRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.HalfLipschitzRecovery.pair_extendible_of_thickness_window,
      ``ExtendibilityPaper.HalfLipschitzRecovery.pair_extendible_positive,
      ``ExtendibilityPaper.HalfLipschitzRecovery.pair_extendible,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_pairs_of_thickness,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_micro_of_thickness,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_micro_of_ratio,
      ``ExtendibilityPaper.HalfLipschitzRecovery.pair_exists_recovery,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_micro_thickness,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_micro_ratio_bound,
      ``ExtendibilityPaper.HalfLipschitzRecovery.larger_micro_all_dimensions] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
