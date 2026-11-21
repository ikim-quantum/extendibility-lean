import ExtendibilityPaper.SectionTen.RoundPreparationSequentialGates
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery

/-! Compilation of a geometric circuit with a record of the gates used. The
construction is that of `exists_plan_with_layers`. The additional conclusion
identifies every gate of the compiled channel with the recovery channel
selected from local extendibility for one admitted configuration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix
namespace ExtendibilityPaper.GeometricCircuitRecovery
open FiniteSystem Geometry Geometry.MicroRecipe PatchCircuit
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {V : Set E}
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable (Γ : Set (Geometry.MicroRecipe.Configuration E))

theorem exists_plan_with_local_gates (hσ : FiniteSource.IsExtendible hV σ Γ)
    {C : Geometry.Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hp : HasProvenance (V:=V) Γ C) :
    ∃ plan : LayerPlan.Sequence (constraints hV σ Γ)
      (sites (H:=H) hV Y) (sites (H:=H) hV Z), plan.geometric = C.pullback H.position ∧
      ∀ γ ∈ plan.localGates, ∃ q : Query (V:=V) Γ, γ = localGate hV σ Γ hσ q := by
  classical
  induction hC with
  | nil Y => exact ⟨.nil (sites_subset hV Y),rfl,fun γ hγ => (List.not_mem_nil hγ).elim⟩
  | @cons L C Y T Z hL hC ih =>
    have hpL := fun i => hp L (by simp) i
    let query : Fin L.count → Query (V:=V) Γ := fun i => (hpL i).choose
    have hgate (i : Fin L.count) : L.gate i = (query i).val.toGate := (hpL i).choose_spec
    obtain ⟨tail,htail,hgates⟩ := ih (fun L hL i => hp L (by simp [hL]) i)
    let step : LayerPlan (constraints hV σ Γ) (sites hV Y) (sites hV T) := {
      layer := L.pullback H.position
      gate := fun i => localGate hV σ Γ hσ (query i)
      support_eq := fun i => by
        ext x
        change x ∈ (config hV Γ (query i)).support ↔ H.position x ∈ (L.gate i).support
        rw [hgate]
        exact (query i).val.mem_ambientConfiguration_support H _ x
      input_eq := fun i => by
        ext x
        change x ∈ (config hV Γ (query i)).input ↔ H.position x ∈ (L.gate i).input
        rw [hgate]
        exact (query i).val.mem_ambientConfiguration_input H _ x
      output_eq := fun i => by
        ext x
        change x ∈ (config hV Γ (query i)).output ↔ H.position x ∈ (L.gate i).output
        rw [hgate]
        exact (query i).val.mem_ambientConfiguration_output H _ x
      source_subset := sites_subset hV Y
      target_subset := sites_subset hV T
      transforms := by
        have ht := (L.transforms_iff Y T).mp hL
        apply ((L.pullback H.position).transforms_iff _ _).mpr
        refine ⟨?_,?_,?_⟩
        · intro i x hx
          apply (mem_sites hV Y x).mpr
          refine ⟨?_,ht.1 i hx⟩
          apply (query i).property.2
          have hs := (L.gate i).input_subset hx
          simpa only [hgate,Geometry.MicroRecipe.Configuration.toGate] using hs
        · intro i x hx
          exact ht.2.1 i ⟨((mem_sites hV T x).mp hx.1).2,hx.2⟩
        · intro x hx
          have hn : H.position x ∉ L.combined.support := by
            simpa only [Layer.combined,Layer.pullback,Gate.pullback,Set.mem_iUnion,Set.mem_preimage] using hx.2
          have hh := ht.2.2 ⟨((mem_sites hV T x).mp hx.1).2,hn⟩
          exact ⟨(mem_sites hV Y x).mpr ⟨((mem_sites hV T x).mp hx.1).1,hh.1⟩,hx.2⟩ }
    refine ⟨.cons step tail,congrArg (List.cons (L.pullback H.position)) htail,?_⟩
    intro γ hγ
    rcases List.mem_append.mp hγ with hγ | hγ
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hγ
      exact ⟨query i,rfl⟩
    · exact hgates γ hγ

end ExtendibilityPaper.GeometricCircuitRecovery

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.GeometricCircuitRecovery.exists_plan_with_local_gates do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the compiled gate record"
