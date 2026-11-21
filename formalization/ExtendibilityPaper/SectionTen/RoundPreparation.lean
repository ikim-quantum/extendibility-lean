import ExtendibilityPaper.SectionTen.RoundPreparationDepth
import ExtendibilityPaper.Quantum.TameTrivialAncilla

/-! A linear-depth physical circuit prepares the actual marginal of the
globally extendible state on every target ball from a fixed-size seed. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem PatchCircuit Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.RoundBall
open GeometricCircuitRecovery Set Metric

private theorem realize_reference {d : ℕ} (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis)
    {V : Set (Ambient d)} (hV : Bornology.IsBounded V) (Γ : Set (Configuration (Ambient d)))
    {Y Z : Finset H.Site}
    (plan : LayerPlan.Sequence (constraints hV (g.state (H.regionSites V hV)) Γ) Y Z) :
    plan.channel.mapState (g.state Y) = g.state Z := by
  let σ := g.state (H.regionSites V hV)
  let ρ : QState (PUnit.{1} × Basis H.siteBasis (H.regionSites V hV)) := (QChannel.addTrivialAncilla (Basis H.siteBasis (H.regionSites V hV))).mapState σ
  have hm : (QChannel.traceLeft PUnit _).mapState ρ = σ :=
    QState.ext (QChannel.traceLeft_addTrivialAncilla σ.val)
  have hmem : ρ ∈ (constraints hV σ Γ).witnessStatesWithAncilla PUnit := by
    change (constraints hV σ Γ).IsConsistent ((QChannel.traceLeft PUnit _).mapState ρ)
    rw [hm]
    intro i
    rfl
  have h := plan.realizes_ancilla PUnit ρ hmem
  apply (QChannel.addTrivialAncilla_mapState_injective : Function.Injective
    ((QChannel.addTrivialAncilla (Basis H.siteBasis Z) : QChannel _ (PUnit.{1} × Basis H.siteBasis Z)).mapState))
  dsimp only [ρ] at h
  simp only [QChannel.ancilla_addTrivialAncilla_state] at h
  have hY := g.consistent plan.source_subset
  have hZ := g.consistent plan.target_subset
  dsimp only [restrictState] at hY hZ
  rwa [show σ = g.state (H.regionSites V hV) from rfl,hY,hZ] at h

theorem physical_round_preparation {d : ℕ} [NeZero d] (center : Ambient d)
    (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis) {r target micro : ℝ}
    (hg : MicroExtendible H g micro r) (hr : 0<r) (hT : r≤target) (hμ : 0<micro)
    (hμ' : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    let Γ := standardScheduledConfigurations d micro r
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    0<step ∧ step<r ∧
    ∃ (C : Circuit (Ambient d))
      (plan : LayerPlan.Sequence (constraints hV (g.state (H.regionSites V hV)) Γ)
        (sites (H:=H) hV Y) (sites (H:=H) hV Z)),
      plan.geometric = C.pullback H.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L∈C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      sites (H:=H) hV Y = H.regionSites Y isBounded_closedBall ∧
      sites (H:=H) hV Z = H.regionSites Z isBounded_closedBall ∧
      plan.channel.mapState (g.state (sites (H:=H) hV Y)) = g.state (sites (H:=H) hV Z) := by
  intro m step Γ V hV Y Z
  obtain ⟨hs,hs',C,hlen,hC,hgates⟩ := round_preparation_depth center hr hT hμ hμ'
  have hp : HasProvenance (V:=V) Γ C := by
    intro L hL j
    obtain ⟨cfg,hcfg,he,_,_,hball,hhost⟩ := hgates L hL j
    exact ⟨⟨cfg,hcfg,hball.trans hhost⟩,he⟩
  obtain ⟨plan,hp⟩ := exists_plan_with_layers hV _ Γ (hg.finiteSource hV) hC hp
  have hsubZ : Z ⊆ V := closedBall_subset_ball (by linarith)
  have eqsites (S : Set (Ambient d)) (hS : Bornology.IsBounded S) (h : S ⊆ V) :
      sites (H:=H) hV S = H.regionSites S hS := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites,H.mem_regionSites]
    exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  exact ⟨hs,hs',C,plan,hp,by simpa [hp,Circuit.pullback] using hlen,hgates,
    eqsites Y _ ((closedBall_subset_closedBall (by linarith)).trans hsubZ),eqsites Z _ hsubZ,
    realize_reference H g hV Γ plan⟩

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionTen.physical_round_preparation do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
