import ExtendibilityPaper.Quantum.OneDimensionalPairRecovery
import ExtendibilityPaper.Geometry.HalfLipschitzPairOneDimensionalInterior

/-!
# The unrestricted one-dimensional hemisphere-pair recovery theorem

The actual glued-sphere injection separates the two named endpoints. The
bounded-component interior is their literal open segment, so the named-endpoint
recovery theorem applies to every region of the original pair configuration.
No endpoint-gap or target enclosing-radius bound is imposed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix
namespace ExtendibilityPaper.HalfLipschitzPairOneDimensionalRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
universe u
variable {R a micro r : ℝ} (p : HalfLipschitzPair 0 R)
variable {H : AmbientSpinSystem.{0,u} (Ambient 1)} {σ : GlobalState H.siteBasis}

/-- Equality of the full configurations, with the input and discarded-side
endpoint labels retained. The intrinsic interior equality is already proved
from the bounded complementary components of the actual sphere. -/
theorem configuration_eq_namedEndpoints :
    p.configuration a=OneDimensionalPairRecovery.configuration (p.lower 0) (p.upper 0) a :=
  p.configuration_eq_fromRegions a

theorem configuration_support_bounded : Bornology.IsBounded (p.configuration a).support := by
  have h := OneDimensionalPairRecovery.configuration_isBounded (p.lower 0) (p.upper 0)
    p.lower_ne_upper a
  have e := congrArg Configuration.support (configuration_eq_namedEndpoints (a:=a) p)
  exact Eq.mpr (congrArg Bornology.IsBounded e) h

/-- Direct interval-scale version. The target radius `R` never bounds the
distance between the two endpoints. -/
theorem pair_extendible_of_four_mul_le
    (hmicro : 0<micro) (hsmall : 4*micro≤r) (hthickness : micro≤a)
    (hσ : MicroExtendible H σ micro r)
    (hp : Bornology.IsBounded (p.configuration a).support) :
    ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (σ.state ((p.configuration a).ambientConfiguration H hp).support) := by
  have h := OneDimensionalPairRecovery.pair_extendible (p.lower 0) (p.upper 0)
    p.lower_ne_upper hmicro hsmall hthickness hσ
  have e := configuration_eq_namedEndpoints (a:=a) p
  revert hp
  generalize p.configuration a = cfg at e ⊢
  subst e
  intro hp
  exact h

/-- The actual broader pair theorem with the unchanged common microscopic
constant and the dimension-one larger-thickness threshold `C(1)=1`. -/
theorem pair_extendible
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants 1).microscopic*r) (hthickness : r≤a)
    (hσ : MicroExtendible H σ micro r)
    (hp : Bornology.IsBounded (p.configuration a).support) :
    ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (σ.state ((p.configuration a).ambientConfiguration H hp).support) := by
  have hbound := mul_le_mul_of_nonneg_right
    OneDimensionalRecovery.common_microscopic_le_quarter hr.le
  exact pair_extendible_of_four_mul_le p hmicro (by linarith) (by linarith) hσ hp

/-- One channel, chosen before the spectator, recovers every correlated
extension of the original broad pair's full-reference state. -/
theorem pair_exists_recovery
    (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants 1).microscopic*r) (hthickness : r≤a)
    (hσ : MicroExtendible H σ micro r)
    (hp : Bornology.IsBounded (p.configuration a).support) :
    let cfg := (p.configuration a).ambientConfiguration H hp
    ∃ T : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (σ.state cfg.support) (cfg.inputReadout H.siteBasis) (cfg.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis cfg.support)),
        partialTraceLeft ρ.val=(σ.state cfg.support).val →
        (T.ancilla A).mapState (((cfg.inputReadout H.siteBasis).ancilla A).mapState ρ)=
          ((cfg.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T,hT⟩ := pair_extendible p hmicro hr hsmall hthickness hσ hp
  exact ⟨T,hT,fun _ _ _ ρ hρ=>hT.on_state ρ hρ⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``configuration_eq_namedEndpoints, ``configuration_support_bounded,
      ``pair_extendible_of_four_mul_le, ``pair_extendible, ``pair_exists_recovery] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.HalfLipschitzPairOneDimensionalRecovery
