import ExtendibilityPaper.SectionNine.Reverse
import ExtendibilityPaper.Quantum.EmptyCoreRecovery
import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates
import ExtendibilityPaper.Geometry.HalfLipschitzPairBounds
import QICLean.Channel.SupportCompletion

/-! An empty core has no spectator correlations to preserve.  Its reverse
channel can prepare the required marginal, including the purifying output. -/
noncomputable section
open Matrix
namespace ExtendibilityPaper.SectionNine

variable {X Y C : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype C] [DecidableEq C]

private theorem prepare_beside_unique [Unique C]
    (ρ : QState (C × X)) (τ : QState (C × Y)) :
    ∃ Φ : QChannel X Y, (Φ.ancilla C).mapState ρ = τ := by
  let ω := (QChannel.traceLeft C Y).mapState τ
  let Φ : QChannel X Y := ⟨tracePrepareMap ω.val,
    tracePrepareMap_isKrausCPTP ω.val ω.positive ω.trace_one⟩
  refine ⟨Φ, QState.ext ?_⟩
  ext ⟨c,y⟩ ⟨c',y'⟩
  rw [Subsingleton.elim c (default : C), Subsingleton.elim c' (default : C)]
  have hn : (∑ x, ρ.val (default,x) (default,x)) = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_unique]
      using ρ.trace_one
  change (idTensorMap (tracePrepareMap ω.val) ρ.val) _ _ = _
  simp only [idTensorMap_apply, tracePrepareMap_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.diag_apply, bipartiteBlock_apply, hn, one_smul]
  change ((QChannel.traceLeft C Y).toLinearMap τ.val) y y' = _
  simp only [QChannel.traceLeft_apply, partialTraceLeft_apply, Fintype.sum_unique]

/-- Reverse recovery holds for every input state when the core register is trivial. -/
theorem reverseExtendible_of_unique_core {B D E : Type*}
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Unique C] (σ : QState (B × C × D × E)) : ReverseExtendible σ :=
  prepare_beside_unique _ _

open FiniteSystem

/-- If the geometric core contains no spin, every support marginal is reverse extendible. -/
theorem reverse_of_empty_site_core {Ω : Type*} [DecidableEq Ω]
    (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (p : FiniteLocalAxioms.Configuration Ω) (hC : p.C = ∅)
    (σ : QState (Basis H p.support)) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H)).mapState σ) := by
  let : IsEmpty (↑p.C) := ⟨fun i => by simpa [hC] using i.property⟩
  let : Unique (Basis H p.C) := inferInstanceAs (Unique ((i : p.C) → H i))
  exact reverseExtendible_of_unique_core _

open Geometry Geometry.MicroRecipe

/-- Above half the radius, every half-Lipschitz pair in positive base
dimension has empty core, including the configurations defined by degree. -/
theorem pair_reverse_of_half_radius_lt {n : ℕ} [NeZero n] {a R : ℝ}
    (p : HalfLipschitzPair n R) (ha : R/2 < a)
    (H : AmbientSpinSystem (Ambient (n+1)))
    (hp : Bornology.IsBounded (p.configuration a).support) (σ : GlobalState H.siteBasis) :
    ReverseExtendible ((QChannel.reindex
      (((p.configuration a).ambientConfiguration H hp).supportCoordinates H.siteBasis)).mapState
      (σ.state ((p.configuration a).ambientConfiguration H hp).support)) := by
  obtain ⟨x,hx⟩ := exists_norm_eq (E := Ambient n) (show (0:ℝ) ≤ 1 by norm_num)
  exact reverse_of_empty_site_core H.siteBasis _ ((p.configuration a).ambientConfiguration_C_eq_empty
    H hp (p.configuration_C_eq_empty x hx ha)) _

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.reverseExtendible_of_unique_core,
      ``ExtendibilityPaper.SectionNine.reverse_of_empty_site_core,
      ``ExtendibilityPaper.SectionNine.pair_reverse_of_half_radius_lt] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
