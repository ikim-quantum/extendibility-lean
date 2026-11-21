import ExtendibilityPaper.Quantum.GeometricGlobalSource

/-! # Empty-core recovery by an actual restriction channel

When C is empty, the retained output B is already part of the input BE.
The restriction channel works for every full reference and every spectator;
no local-extendibility or geometric scale hypothesis is required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable (p : FiniteLocalAxioms.Configuration Ω)
variable (H : Ω→Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]

theorem output_subset_input_of_C_eq_empty (hC : p.C=∅) : p.output⊆p.input := by
  simp only [output,hC,Finset.union_empty,input]
  exact Finset.subset_union_left

/-- The single physical channel is chosen before the reference and spectator. -/
def emptyCoreChannel (hC : p.C=∅) : QChannel (Basis H p.input) (Basis H p.output) :=
  restriction (p.output_subset_input_of_C_eq_empty hC)

/-- Composing the actual restriction with the input readout is exactly the
output readout, hence satisfies the purification-based recovery predicate. -/
theorem emptyCoreChannel_recoveryFor (hC : p.C=∅)
    (σ : QState (Basis H p.support)) :
    RecoveryFor σ (p.inputReadout H) (p.outputReadout H) (p.emptyCoreChannel H hC) := by
  unfold RecoveryFor
  change Matrix.idTensorMap
    (((restriction (H:=H) (p.output_subset_input_of_C_eq_empty hC)).toLinearMap).comp
      (restriction p.input_subset).toLinearMap) (canonicalPurification σ)=
    Matrix.idTensorMap (restriction p.output_subset).toLinearMap (canonicalPurification σ)
  rw [restriction_comp_linearMap]

theorem extendible_of_C_eq_empty (hC : p.C=∅)
    (σ : QState (Basis H p.support)) : p.Extendible H σ :=
  ⟨p.emptyCoreChannel H hC,p.emptyCoreChannel_recoveryFor H hC σ⟩

end ExtendibilityPaper.FiniteLocalAxioms.Configuration

namespace ExtendibilityPaper.Geometry.MicroRecipe.Configuration
open FiniteSystem
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (q : Configuration E) (H : AmbientSpinSystem.{u,v} E)
variable (hq : Bornology.IsBounded q.support)

theorem ambientConfiguration_C_eq_empty (hC : q.C=∅) :
    (q.ambientConfiguration H hq).C=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (q.mem_ambientConfiguration_C H hq i).mp hi
  simp only [hC,Set.mem_empty_iff_false] at h

/-- Every state on the full geometric configuration is recoverable by the
same restriction channel when the actual geometric core is empty. -/
theorem extendible_of_C_eq_empty (hC : q.C=∅)
    (σ : QState (Basis H.siteBasis (q.ambientConfiguration H hq).support)) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis σ := by
  have hc := q.ambientConfiguration_C_eq_empty H hq hC
  generalize hp : q.ambientConfiguration H hq=p at hc σ ⊢
  apply FiniteLocalAxioms.Configuration.extendible_of_C_eq_empty
  exact hc

/-- In particular the unchanged full marginal of any given global state
has empty-core recovery, without a microscopic hypothesis. -/
theorem extendible_global_of_C_eq_empty (hC : q.C=∅)
    (σ : GlobalState H.siteBasis) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (σ.state (q.ambientConfiguration H hq).support) :=
  q.extendible_of_C_eq_empty H hq hC _

end ExtendibilityPaper.Geometry.MicroRecipe.Configuration

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.output_subset_input_of_C_eq_empty,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.emptyCoreChannel,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.emptyCoreChannel_recoveryFor,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.extendible_of_C_eq_empty,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.ambientConfiguration_C_eq_empty,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.extendible_of_C_eq_empty,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.extendible_global_of_C_eq_empty] do
    unless (←getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
