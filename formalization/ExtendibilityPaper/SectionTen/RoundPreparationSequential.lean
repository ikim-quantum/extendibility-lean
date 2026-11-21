import ExtendibilityPaper.SectionTen.RoundPreparation
import ExtendibilityPaper.SectionTen.RoundPreparationSequentialCompile
import ExtendibilityPaper.SectionTen.RoundPreparationSequentialDensity

/-! Sequential form of round preparation. The circuit of
`physical_round_preparation` is assembled from shell-supported passes and
compiled with the recovery channels selected from local extendibility. Each
physical site is acted on by at most `9*m` gates of the compiled channel,
where `m` depends only on the dimension. Summing over the sites of the host
bounds the number of gates with nonempty support linearly in the number of
sites, and a uniform local density turns this into a bound by volume. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem PatchCircuit Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.RoundBall
open GeometricCircuitRecovery Set Metric MeasureTheory

/-- The compiled channel maps the reference marginal on the seed to the
reference marginal on the target, exactly. -/
theorem sequence_realizes_reference {d : ℕ} (H : AmbientSpinSystem (Ambient d))
    (g : GlobalState H.siteBasis) {V : Set (Ambient d)} (hV : Bornology.IsBounded V)
    (Γ : Set (Configuration (Ambient d))) {Y Z : Finset H.Site}
    (plan : LayerPlan.Sequence (constraints hV (g.state (H.regionSites V hV)) Γ) Y Z) :
    plan.channel.mapState (g.state Y) = g.state Z := by
  let σ := g.state (H.regionSites V hV)
  let ρ : QState (PUnit.{1} × Basis H.siteBasis (H.regionSites V hV)) :=
    (QChannel.addTrivialAncilla (Basis H.siteBasis (H.regionSites V hV))).mapState σ
  have hm : (QChannel.traceLeft PUnit _).mapState ρ = σ :=
    QState.ext (QChannel.traceLeft_addTrivialAncilla σ.val)
  have hmem : ρ ∈ (constraints hV σ Γ).witnessStatesWithAncilla PUnit := by
    change (constraints hV σ Γ).IsConsistent ((QChannel.traceLeft PUnit _).mapState ρ)
    rw [hm]
    intro i
    rfl
  have h := plan.realizes_ancilla PUnit ρ hmem
  apply (QChannel.addTrivialAncilla_mapState_injective : Function.Injective
    ((QChannel.addTrivialAncilla (Basis H.siteBasis Z) :
      QChannel _ (PUnit.{1} × Basis H.siteBasis Z)).mapState))
  dsimp only [ρ] at h
  simp only [QChannel.ancilla_addTrivialAncilla_state] at h
  have hY := g.consistent plan.source_subset
  have hZ := g.consistent plan.target_subset
  dsimp only [restrictState] at hY hZ
  rwa [show σ = g.state (H.regionSites V hV) from rfl,hY,hZ] at h

/-- Round preparation with bounded use of every site. The circuit, its depth,
its canonical gates and the exact preparation identity are those of
`physical_round_preparation`. In addition every gate of the compiled channel
is the recovery channel selected from local extendibility for one standard
configuration, every point of space and every physical site is touched in at
most `9*m` parallel layers, the serialized physical circuit applies at most
`9*m` gates to each site, and the number of gates with nonempty support is at
most `9*m` times the number of sites of the host. None of these constants
depends on the target radius. -/
theorem round_preparation_sequential {d : ℕ} [NeZero d] (center : Ambient d)
    (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis) {r target micro : ℝ}
    (hg : MicroExtendible H g micro r) (hr : 0 < r) (hT : r ≤ target) (hμ : 0 < micro)
    (hμ' : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    let Γ := standardScheduledConfigurations d micro r
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    0 < step ∧ step < r ∧
    ∃ (C : Circuit (Ambient d))
      (plan : LayerPlan.Sequence (constraints hV (g.state (H.regionSites V hV)) Γ)
        (sites (H:=H) hV Y) (sites (H:=H) hV Z)),
      plan.geometric = C.pullback H.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      (∀ γ ∈ plan.localGates, ∃ q : Query (V:=V) Γ,
        γ = localGate hV (g.state (H.regionSites V hV)) Γ (hg.finiteSource hV) q) ∧
      sites (H:=H) hV Y = H.regionSites Y isBounded_closedBall ∧
      sites (H:=H) hV Z = H.regionSites Z isBounded_closedBall ∧
      plan.channel.mapState (g.state (sites (H:=H) hV Y)) = g.state (sites (H:=H) hV Z) ∧
      (∀ x, siteActivity C x ≤ 9*m) ∧
      (∀ i, siteActivity plan.geometric i ≤ 9*m) ∧
      (∀ i, plan.gateUses i ≤ 9*m) ∧
      (∀ i, siteActivity plan.serialGeometric i ≤ 9*m) ∧
      plan.gateVolume ≤ 9*m*(H.regionSites V hV).card ∧
      plan.nontrivialGateCount ≤ 9*m*(H.regionSites V hV).card := by
  intro m step Γ V hV Y Z
  obtain ⟨hs,hs',C,hlen,hC,hgates,hact⟩ :=
    round_preparation_sequential_circuit center hr hT hμ hμ'
  have hp : HasProvenance (V:=V) Γ C := by
    intro L hL j
    obtain ⟨cfg,hcfg,he,_,_,hball,hhost⟩ := hgates L hL j
    exact ⟨⟨cfg,hcfg,hball.trans hhost⟩,he⟩
  obtain ⟨plan,hgeo,hlocal⟩ :=
    exists_plan_with_local_gates hV _ Γ (hg.finiteSource hV) hC hp
  have hsubZ : Z ⊆ V := closedBall_subset_ball (by linarith)
  have eqsites (S : Set (Ambient d)) (hS : Bornology.IsBounded S) (h : S ⊆ V) :
      sites (H:=H) hV S = H.regionSites S hS := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites,H.mem_regionSites]
    exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  have hsite : ∀ i, siteActivity plan.geometric i ≤ 9*m := by
    intro i
    rw [hgeo,siteActivity_pullback]
    exact hact _
  have huse : ∀ i, plan.gateUses i ≤ 9*m := by
    intro i
    rw [plan.gateUses_eq_siteActivity]
    exact hsite i
  exact ⟨hs,hs',C,plan,hgeo,by simpa [hgeo,Circuit.pullback] using hlen,hgates,hlocal,
    eqsites Y _ ((closedBall_subset_closedBall (by linarith)).trans hsubZ),eqsites Z _ hsubZ,
    sequence_realizes_reference H g hV Γ plan,hact,hsite,huse,
    fun i => (plan.siteActivity_serialGeometric i).trans_le (huse i),
    plan.gateVolume_le (fun i _ => huse i),plan.nontrivialGateCount_le (fun i _ => huse i)⟩

/-- Under a uniform local density, with at most `K` sites in every ball of
radius `ℓ`, the same preparation uses a number of gate-site incidences, and
hence of gates with nonempty support, bounded by the volume of the ball of
radius `target+2*r+ℓ/2` in units of the volume of a ball of radius `ℓ/2`. -/
theorem round_preparation_sequential_volume {d : ℕ} [NeZero d] (center : Ambient d)
    (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis) {r target micro ℓ : ℝ}
    {K : ℕ} (hg : MicroExtendible H g micro r) (hr : 0 < r) (hT : r ≤ target) (hμ : 0 < micro)
    (hμ' : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hℓ : 0 < ℓ) (hdens : LocalDensity H ℓ K) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    let Γ := standardScheduledConfigurations d micro r
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    ∃ (C : Circuit (Ambient d))
      (plan : LayerPlan.Sequence (constraints hV (g.state (H.regionSites V hV)) Γ)
        (sites (H:=H) hV Y) (sites (H:=H) hV Z)),
      plan.geometric = C.pullback H.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      (∀ γ ∈ plan.localGates, ∃ q : Query (V:=V) Γ,
        γ = localGate hV (g.state (H.regionSites V hV)) Γ (hg.finiteSource hV) q) ∧
      plan.channel.mapState (g.state (sites (H:=H) hV Y)) = g.state (sites (H:=H) hV Z) ∧
      (∀ i, plan.gateUses i ≤ 9*m) ∧
      plan.nontrivialGateCount ≤ plan.gateVolume ∧
      plan.gateVolume ≤ 9*m*(K*packingBound d ((target+2*r)/ℓ)) ∧
      (plan.gateVolume : ℝ) ≤ 9*m*(K*((volume (ball center (target+2*r+ℓ/2))).toReal /
        (volume (ball (0 : Ambient d) (ℓ/2))).toReal + 1)) := by
  intro m step Γ V hV Y Z
  obtain ⟨_,_,C,plan,hgeo,hlen,hgates,hlocal,_,_,hstate,_,_,huse,_,hvol,_⟩ :=
    round_preparation_sequential center H g hg hr hT hμ hμ'
  have hR : 0 ≤ target+2*r := by linarith
  have hcard := hdens.card_regionSites_ball_le hℓ center hR
  have hcard' := hdens.card_regionSites_ball_le_volume hℓ center hR
  have hnat : plan.gateVolume ≤ 9*m*(K*packingBound d ((target+2*r)/ℓ)) :=
    hvol.trans (Nat.mul_le_mul_left _ hcard)
  refine ⟨C,plan,hgeo,hlen,hgates,hlocal,hstate,huse,plan.nontrivialGateCount_le_gateVolume,
    hnat,?_⟩
  have hreal : (plan.gateVolume : ℝ) ≤ ((9*m : ℕ) : ℝ)*((H.regionSites V hV).card : ℝ) := by
    exact_mod_cast hvol
  have hnonneg : (0 : ℝ) ≤ ((9*m : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := hreal.trans (mul_le_mul_of_nonneg_left hcard' hnonneg)
  simpa using h

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionTen.round_preparation_sequential,
      ``ExtendibilityPaper.SectionTen.round_preparation_sequential_volume] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
