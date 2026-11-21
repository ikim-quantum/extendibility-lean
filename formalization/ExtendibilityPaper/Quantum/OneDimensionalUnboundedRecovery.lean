import ExtendibilityPaper.Geometry.OneDimensionalUnboundedCircuit
import ExtendibilityPaper.Quantum.OneDimensionalRecovery

/-!
# Recovery for arbitrary one-dimensional endpoint separation

The target configuration and its full-reference state are unchanged. An
auxiliary enclosing radius is used internally to invoke the actual interval
circuit, so the target endpoints need not fit any supplied reference radius.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix
namespace ExtendibilityPaper.OneDimensionalUnboundedRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
universe u
variable {H : AmbientSpinSystem.{0,u} (Ambient 1)}
  {σ : GlobalState H.siteBasis} {micro r a : ℝ}

/-- A radius-free point-base target is recovered by original-scale channels.
The actual affine-fiber lens, rather than a target gap bound, is the geometry
needed here. -/
theorem graphLens_extendible
    (hmicro : 0<micro) (hsmall : 4*micro≤r) (hthickness : micro≤a)
    (hσ : MicroExtendible H σ micro r)
    (g : GraphLens (Ambient 0)) (Φ : (Ambient 0 × ℝ) ≃ₜ Ambient 1)
    (q n : Ambient 0 → Ambient 1)
    (hΦ : EqOn Φ (fun p=>q p.1+p.2 • n p.1) g.closedLens)
    (hp : Bornology.IsBounded (g.pushforwardConfiguration Φ a).support) :
    ((g.pushforwardConfiguration Φ a).ambientConfiguration H hp).Extendible H.siteBasis
      (σ.state ((g.pushforwardConfiguration Φ a).ambientConfiguration H hp).support) :=
  OneDimensionalRecovery.point_recipe_extendible hmicro hsmall hthickness hσ
    (g.unboundedPointRecipe Φ q n hΦ (hmicro.trans_le hthickness)) hp

/-- The same physical channel works for every correlated extension of the
literal target's full reference; the spectator is chosen after the channel. -/
theorem graphLens_exists_recovery
    (hmicro : 0<micro) (hsmall : 4*micro≤r) (hthickness : micro≤a)
    (hσ : MicroExtendible H σ micro r)
    (g : GraphLens (Ambient 0)) (Φ : (Ambient 0 × ℝ) ≃ₜ Ambient 1)
    (q n : Ambient 0 → Ambient 1)
    (hΦ : EqOn Φ (fun p=>q p.1+p.2 • n p.1) g.closedLens)
    (hp : Bornology.IsBounded (g.pushforwardConfiguration Φ a).support) :
    let cfg := (g.pushforwardConfiguration Φ a).ambientConfiguration H hp
    ∃ T : QChannel (Basis H.siteBasis cfg.input) (Basis H.siteBasis cfg.output),
      RecoveryFor (σ.state cfg.support) (cfg.inputReadout H.siteBasis) (cfg.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis cfg.support)),
        partialTraceLeft ρ.val=(σ.state cfg.support).val →
        (T.ancilla A).mapState (((cfg.inputReadout H.siteBasis).ancilla A).mapState ρ)=
          ((cfg.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T,hT⟩ := graphLens_extendible hmicro hsmall hthickness hσ g Φ q n hΦ hp
  exact ⟨T,hT,fun _ _ _ ρ hρ=>hT.on_state ρ hρ⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``graphLens_extendible, ``graphLens_exists_recovery] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.OneDimensionalUnboundedRecovery
