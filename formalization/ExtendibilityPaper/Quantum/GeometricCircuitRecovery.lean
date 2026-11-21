import ExtendibilityPaper.Geometry.MicroRecipeGate
import ExtendibilityPaper.Quantum.GeometricFiniteSource
import ExtendibilityPaper.Quantum.GlobalState
import ExtendibilityPaper.Quantum.PatchLayer
import ExtendibilityPaper.Geometry.TameGrowthCausalPullback

/-! Recoverability from an actual geometric circuit inside one supplied
finite reference. Local recovery tests determine all gates; the common full
reference purification supplies the correlated witness for their composition. -/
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

abbrev Query := {q : Geometry.MicroRecipe.Configuration E // q ∈ Γ ∧ q.support ⊆ V}

def config (i : Query (V:=V) Γ) : FiniteLocalAxioms.Configuration H.Site := i.val.ambientConfiguration H (hV.subset i.property.2)

theorem available (i : Query (V:=V) Γ) :
    (config (H:=H) hV Γ i).support ⊆ H.regionSites V hV :=
  i.val.ambientConfiguration_support_subset H (hV.subset i.property.2) hV i.property.2

def constraints : LocalConstraints H.siteBasis (H.regionSites V hV) (Query (V:=V) Γ) where
  patch i := (config hV Γ i).support
  patch_subset := available hV Γ
  reference i := restrictState (H:=H.siteBasis) (available hV Γ i) σ

def localGate (hσ : FiniteSource.IsExtendible hV σ Γ) (i : Query (V:=V) Γ) :
    LocalGate (constraints hV σ Γ) where
  query := i
  input := (config hV Γ i).input
  output := (config hV Γ i).output
  input_subset := (config hV Γ i).input_subset
  output_subset := (config hV Γ i).output_subset
  recovery := (hσ i.val i.property.1 i.property.2).choose
  recovers := (hσ i.val i.property.1 i.property.2).choose_spec

def sites (Y : Set E) : Finset H.Site := by
  classical
  exact (H.regionSites V hV).filter (fun i => H.position i ∈ Y)

@[simp] theorem mem_sites (Y : Set E) (i : H.Site) :
    i ∈ sites (H:=H) hV Y ↔ H.position i ∈ V ∧ H.position i ∈ Y := by
  classical
  simp only [sites,Finset.mem_filter,H.mem_regionSites]

theorem sites_subset (Y : Set E) : sites (H:=H) hV Y ⊆ H.regionSites V hV := by
  classical
  exact Finset.filter_subset _ _

def HasProvenance (C : Geometry.Circuit E) : Prop :=
  ∀ L ∈ C, ∀ i : Fin L.count, ∃ q : Query (V:=V) Γ, L.gate i = q.val.toGate

/-- Compile each original layer after discarding unused intermediate points
outside the supplied host. The caller supplies only geometric provenance. -/
theorem exists_plan_with_layers (hσ : FiniteSource.IsExtendible hV σ Γ)
    {C : Geometry.Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hp : HasProvenance (V:=V) Γ C) :
    ∃ plan : LayerPlan.Sequence (constraints hV σ Γ)
      (sites (H:=H) hV Y) (sites (H:=H) hV Z), plan.geometric = C.pullback H.position := by
  classical
  induction hC with
  | nil Y => exact ⟨.nil (sites_subset hV Y),rfl⟩
  | @cons L C Y T Z hL hC ih =>
    have hpL := fun i => hp L (by simp) i
    let query : Fin L.count → Query (V:=V) Γ := fun i => (hpL i).choose
    have hgate (i : Fin L.count) : L.gate i = (query i).val.toGate := (hpL i).choose_spec
    obtain ⟨tail,htail⟩ := ih (fun L hL i => hp L (by simp [hL]) i)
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
    exact ⟨.cons step tail,congrArg (List.cons (L.pullback H.position)) htail⟩

theorem exists_plan (hσ : FiniteSource.IsExtendible hV σ Γ)
    {C : Geometry.Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hp : HasProvenance (V:=V) Γ C) :
    Nonempty (LayerPlan.Sequence (constraints hV σ Γ)
      (sites (H:=H) hV Y) (sites (H:=H) hV Z)) := by
  obtain ⟨plan,_⟩ := exists_plan_with_layers hV σ Γ hσ hC hp
  exact ⟨plan⟩

/-- The compiled channel passes the actual full-reference purification
test. In particular, all discarded physical factors remain in the test's
reference system rather than being dropped from the recovery assumption. -/
theorem locallyRecoverable_of_circuit (hσ : FiniteSource.IsExtendible hV σ Γ)
    {C : Geometry.Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hp : HasProvenance (V:=V) Γ C) :
    LocallyRecoverable σ (restriction (H:=H.siteBasis) (sites_subset hV Y))
      (restriction (H:=H.siteBasis) (sites_subset hV Z)) := by
  obtain ⟨c⟩ := exists_plan hV σ Γ hσ hC hp
  refine ⟨c.channel,?_⟩
  have hm : (QChannel.traceLeft (Basis H.siteBasis (H.regionSites V hV))
      (Basis H.siteBasis (H.regionSites V hV))).mapState σ.purification = σ :=
    QState.ext (canonicalPurification_marginal σ)
  have hmem : σ.purification ∈ (constraints hV σ Γ).witnessStatesWithAncilla
      (Basis H.siteBasis (H.regionSites V hV)) := by
    change (constraints hV σ Γ).IsConsistent
      ((QChannel.traceLeft _ _).mapState σ.purification)
    rw [hm]
    intro i
    rfl
  have h := congrArg QState.val (c.realizes_ancilla _ σ.purification hmem)
  unfold RecoveryFor
  change idTensorMapLM (c.channel.toLinearMap.comp
    (restriction (H:=H.siteBasis) (sites_subset hV Y)).toLinearMap) (canonicalPurification σ) = _
  rw [idTensorMapLM_comp]
  exact h

private theorem recovery_congr {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] (g : GlobalState H)
    {W W' Y Y' Z Z' : Finset Ω} (hW : W=W') (hY : Y=Y') (hZ : Z=Z')
    (hy : Y ⊆ W) (hz : Z ⊆ W) (hy' : Y' ⊆ W') (hz' : Z' ⊆ W') :
    LocallyRecoverable (g.state W) (restriction hy) (restriction hz) ↔
      LocallyRecoverable (g.state W') (restriction hy') (restriction hz') := by
  subst W' Y' Z'
  rfl

set_option maxHeartbeats 800000 in
/-- Global-state specialization with only literal microscopic tests and
an actual geometric circuit. Its conclusion is the original target BCDE
recoverability statement, not merely recovery of its uncorrelated density. -/
theorem configuration_extendible_of_circuit (g : GlobalState H.siteBasis)
    (target : Geometry.MicroRecipe.Configuration E)
    (htarget : Bornology.IsBounded target.support)
    (hglobal : ∀ q ∈ Γ, ∀ hq : Bornology.IsBounded q.support,
      (q.ambientConfiguration H hq).Extendible H.siteBasis
        (g.state (q.ambientConfiguration H hq).support))
    {C : Geometry.Circuit E} (hC : C.Transforms target.input target.output)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count, ∃ q ∈ Γ,
      L.gate i = q.toGate ∧ q.support ⊆ target.support) :
    (target.ambientConfiguration H htarget).Extendible H.siteBasis
      (g.state (target.ambientConfiguration H htarget).support) := by
  have hlocal : FiniteSource.IsExtendible htarget (g.state (H.regionSites target.support htarget)) Γ := by
    intro q hq hsupport
    have hh := hglobal q hq (htarget.subset hsupport)
    dsimp only [FiniteSource.reference]
    rw [g.consistent]
    exact hh
  have hprov : HasProvenance (V:=target.support) Γ C := by
    intro L hL i
    obtain ⟨q,hq,heq,hs⟩ := hp L hL i
    exact ⟨⟨q,hq,hs⟩,heq⟩
  have h := locallyRecoverable_of_circuit htarget (g.state (H.regionSites target.support htarget))
    Γ hlocal hC hprov
  have hin : sites (H:=H) htarget target.input = (target.ambientConfiguration H htarget).input := by
    ext i
    simp only [mem_sites,Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_input]
    exact ⟨fun hi => hi.2,fun hi => ⟨target.input_subset_support hi,hi⟩⟩
  have hout : sites (H:=H) htarget target.output = (target.ambientConfiguration H htarget).output := by
    ext i
    simp only [mem_sites,Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_output]
    exact ⟨fun hi => hi.2,fun hi => ⟨target.output_subset_support hi,hi⟩⟩
  unfold FiniteLocalAxioms.Configuration.Extendible
    FiniteLocalAxioms.Configuration.inputReadout FiniteLocalAxioms.Configuration.outputReadout
  exact (recovery_congr g (target.ambientConfiguration_support H htarget).symm hin hout
    (sites_subset htarget target.input) (sites_subset htarget target.output) _ _).mp h

end ExtendibilityPaper.GeometricCircuitRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.GeometricCircuitRecovery.exists_plan,
      ``ExtendibilityPaper.GeometricCircuitRecovery.locallyRecoverable_of_circuit,
      ``ExtendibilityPaper.GeometricCircuitRecovery.configuration_extendible_of_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
