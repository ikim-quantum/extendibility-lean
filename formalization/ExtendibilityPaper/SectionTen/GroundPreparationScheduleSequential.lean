import ExtendibilityPaper.SectionTen.GroundPreparationSchedule
import ExtendibilityPaper.SectionTen.RoundPreparationSequentialCircuit

/-! Sequential form of ground-state preparation from the support condition.
The circuit of `round_preparation_sequential_circuit` has the depth and gates
of `round_preparation_depth`, and every physical site lies in the support of
a gate in at most `9*m` layers, independently of the target radius. Its
compilation into thinned Lemma 10.17 gates keeps all layers. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open LocalHamiltonian Set Metric
open Geometry.MicroRecipe (HalfLipschitzPair)

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem ground_round_preparation_sequential (center : Ambient (n+1))
    (H : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian H.siteBasis ι)
    {r target micro thin rH : ℝ} (hr : 0 < r) (hT : r ≤ target) (hμ : 0 < micro)
    (hμ' : micro ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hthin : 0 < thin) (hle : thin ≤ micro) (hrange : rH < thin)
    (hc : K.CommutingOn (H.regionSites (ball center (target+2*r)) isBounded_ball))
    (w : QState (Basis H.siteBasis (H.regionSites (ball center (target+2*r)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.support i ⊆ H.regionSites (ball center (target+2*r)) isBounded_ball →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (H.position x) (H.position y) ≤ rH)
    (hsupp : ∀ f : HalfLipschitzPair n r, ScheduledPair center micro r target f →
      ThinSupportCondition (H:=H) (isBounded_ball (x:=center) (r:=target+2*r)) K
        (f.configuration thin) (f.configuration micro) (f.configuration_stronger hle)) :
    let m := packingBound (n+1) 32
    let step := scheduleGrowth m (macroNetScale r)
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    0 < step ∧ step < r ∧
    ∃ plan : K.GrowthSequence (H.regionSites V hV) (sites (H:=H) hV Y) (sites (H:=H) hV Z),
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ i : H.Site, siteActivity plan.geometric i ≤ 9*m) ∧
      ∀ ρ : QState (Basis H.siteBasis (sites (H:=H) hV Y)), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) := by
  intro m step V hV Y Z
  obtain ⟨hs, hs', C, hlen, hC, hgates, hact⟩ :=
    round_preparation_sequential_circuit center hr hT hμ hμ'
  obtain ⟨plan, hp, hzero⟩ := ground_preparation_of_standard_circuit center H K hthin hle hrange
    hc w hw hdiam hsupp hC hgates
  refine ⟨hs, hs', plan, by simpa [hp, Circuit.pullback] using hlen, fun i => ?_, hzero⟩
  rw [hp, siteActivity_pullback]
  exact hact _

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionTen.ground_round_preparation_sequential do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
