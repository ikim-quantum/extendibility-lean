import ExtendibilityPaper.SectionTen.GroundPreparationScheduleThin
import ExtendibilityPaper.SectionTen.RoundPreparationDepth
import ExtendibilityPaper.SectionTen.LocalExtendibility
import ExtendibilityPaper.Geometry.HalfLipschitzPointProvenance

/-! Ground-state preparation on round balls from the support condition
(the first informal consequence after Lemma 10.17).

The geometric circuit is the one of `round_preparation_depth`. Each of its
gates is a standard configuration `f.configuration micro` of a
half-Lipschitz hemisphere pair `f`. The quantum gate is Lemma 10.17 for the
same pair at a smaller thickness `thin`:

* `B` is the `B` region of `f.configuration thin`;
* `B'C` is its `C` region, and all other sites of its support are erased;
* `B̃` is the input of the original gate, the `micro`-neighborhood of the
  lower hemisphere, which the run places inside the current region;
* `B̂ = B̃ ∪ B'C`.

The only assumption on ground spaces is Eq. `eq:supps_assumption_v2` for
these windows, one for each hemisphere pair admitted by the schedule. The
compiled circuit has the layers of the geometric circuit and sends every
ground state on the seed ball to a ground state on the target ball. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open LocalHamiltonian Set Metric
open Geometry.MicroRecipe (Configuration HalfLipschitzPair standardScheduledConfigurations)

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The hemisphere pairs whose standard gate the round schedule may use: the
gate is in the canonical scheduled family and one reference ball contains
it inside the host of the target. -/
def ScheduledPair (center : Ambient (n+1)) (micro r target : ℝ) (f : HalfLipschitzPair n r) :
    Prop :=
  f.configuration micro ∈ standardScheduledConfigurations (n+1) micro r ∧
    ∃ c ∈ (f.configuration micro).support,
      (f.configuration micro).support ⊆ ball c r ∧ ball c r ⊆ ball center (target+2*r)

/-- Every scheduled gate admits its thinning: the original run supplies the
window, the hemisphere gap supplies the term cover. -/
theorem scheduled_gate_thinning {center : Ambient (n+1)} {H : AmbientSpinSystem.{0,0} (Ambient (n+1))}
    {K : LocalHamiltonian H.siteBasis ι} {r target micro thin rH : ℝ}
    (hthin : 0 < thin) (hle : thin ≤ micro) (hrange : rH < thin)
    (hsupp : ∀ f : HalfLipschitzPair n r, ScheduledPair center micro r target f →
      ThinSupportCondition (H:=H) (isBounded_ball (x:=center) (r:=target+2*r)) K
        (f.configuration thin) (f.configuration micro) (f.configuration_stronger hle))
    {gate : Gate (Ambient (n+1))} (hgate : StandardGateInCenteredBall center micro r target gate) :
    ∃ (p q : Configuration (Ambient (n+1))) (h : p.Stronger q), gate = q.toGate ∧
      (∀ x ∈ p.C, ∀ y, dist x y ≤ rH → y ∈ p.support) ∧
      ThinSupportCondition (H:=H) (isBounded_ball (x:=center) (r:=target+2*r)) K p q h := by
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r hcfg
  exact ⟨f.configuration thin, f.configuration micro, f.configuration_stronger hle, he,
    fun x hx y hxy => f.configuration_gap hthin hx (hxy.trans_lt hrange),
    hsupp f ⟨hcfg, c, hcs, hball, hhost⟩⟩

/-- Compilation of any run of standard gates hosted in the witness ball.
The channel is the composition, layer by layer, of the thinned Lemma 10.17
gates, and it preserves zero energy. -/
theorem ground_preparation_of_standard_circuit (center : Ambient (n+1))
    (H : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian H.siteBasis ι)
    {r target micro thin rH : ℝ} (hthin : 0 < thin) (hle : thin ≤ micro) (hrange : rH < thin)
    (hc : K.CommutingOn (H.regionSites (ball center (target+2*r)) isBounded_ball))
    (w : QState (Basis H.siteBasis (H.regionSites (ball center (target+2*r)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.support i ⊆ H.regionSites (ball center (target+2*r)) isBounded_ball →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (H.position x) (H.position y) ≤ rH)
    (hsupp : ∀ f : HalfLipschitzPair n r, ScheduledPair center micro r target f →
      ThinSupportCondition (H:=H) (isBounded_ball (x:=center) (r:=target+2*r)) K
        (f.configuration thin) (f.configuration micro) (f.configuration_stronger hle))
    {C : Circuit (Ambient (n+1))} {Y Z : Set (Ambient (n+1))} (hC : C.Transforms Y Z)
    (hgates : ∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) :
    let hV : Bornology.IsBounded (ball center (target+2*r)) := isBounded_ball
    ∃ plan : K.GrowthSequence (H.regionSites (ball center (target+2*r)) hV)
        (sites (H:=H) hV Y) (sites (H:=H) hV Z),
      plan.geometric = C.pullback H.position ∧
      ∀ ρ : QState (Basis H.siteBasis (sites (H:=H) hV Y)), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) := by
  intro hV
  obtain ⟨plan, hp⟩ := exists_growthSequence hV hdiam w hw hC
    (fun L hL i => scheduled_gate_thinning hthin hle hrange hsupp (hgates L hL i))
  exact ⟨plan, hp, fun ρ hz => plan.channel_zeroEnergy
    (fun U hU => LocalHamiltonian.CommutingOn.restrict K hc hU w) ρ hz⟩

/-- **Ground-state preparation on a round ball from the support condition.**
For a commuting frustration-free Hamiltonian of range `rH < thin ≤ micro`
whose reduced ground projectors satisfy Eq. `eq:supps_assumption_v2` on the
windows of the scheduled gates, the circuit of `round_preparation_depth`,
with `(1+⌈(target-r)/step⌉)·m` parallel layers, maps every ground state on
the seed ball of radius `r-step` to a ground state on the target ball. -/
theorem ground_round_preparation (center : Ambient (n+1))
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
    ∃ (C : Circuit (Ambient (n+1)))
      (plan : K.GrowthSequence (H.regionSites V hV) (sites (H:=H) hV Y) (sites (H:=H) hV Z)),
      plan.geometric = C.pullback H.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      sites (H:=H) hV Y = H.regionSites Y isBounded_closedBall ∧
      sites (H:=H) hV Z = H.regionSites Z isBounded_closedBall ∧
      ∀ ρ : QState (Basis H.siteBasis (sites (H:=H) hV Y)), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) := by
  intro m step V hV Y Z
  obtain ⟨hs, hs', C, hlen, hC, hgates⟩ := round_preparation_depth center hr hT hμ hμ'
  obtain ⟨plan, hp, hzero⟩ := ground_preparation_of_standard_circuit center H K hthin hle hrange
    hc w hw hdiam hsupp hC hgates
  have hsubZ : Z ⊆ V := closedBall_subset_ball (by linarith)
  have eqsites (S : Set (Ambient (n+1))) (hS : Bornology.IsBounded S) (h : S ⊆ V) :
      sites (H:=H) hV S = H.regionSites S hS := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites, H.mem_regionSites]
    exact ⟨And.right, fun hi => ⟨h hi, hi⟩⟩
  exact ⟨hs, hs', C, plan, hp, by simpa [hp, Circuit.pullback] using hlen, hgates,
    eqsites Y _ ((closedBall_subset_closedBall (by linarith)).trans hsubZ), eqsites Z _ hsubZ,
    hzero⟩

/-- **The LTQO form.** Let `A` be the `thin`-neighborhood of the lower
hemisphere of a scheduled pair. `(A, ℓ)`-LTQO with `thin + ℓ ≤ micro`, for
every scheduled pair, implies the support condition, hence the linear-depth
preparation of ground states on round balls. -/
theorem ground_round_preparation_of_ltqo (center : Ambient (n+1))
    (H : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian H.siteBasis ι)
    {r target micro thin rH ℓ : ℝ} (hr : 0 < r) (hT : r ≤ target) (hμ : 0 < micro)
    (hμ' : micro ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hthin : 0 < thin) (hrange : rH < thin) (hℓ : 0 < ℓ) (hℓ' : thin + ℓ ≤ micro)
    (hc : K.CommutingOn (H.regionSites (ball center (target+2*r)) isBounded_ball))
    (w : QState (Basis H.siteBasis (H.regionSites (ball center (target+2*r)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.support i ⊆ H.regionSites (ball center (target+2*r)) isBounded_ball →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (H.position x) (H.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r, ScheduledPair center micro r target f →
      K.LTQO (sites_mono (H:=H) (isBounded_ball (x:=center) (r:=target+2*r))
        (self_subset_thickening hℓ (f.configuration thin).input))) :
    let m := packingBound (n+1) 32
    let step := scheduleGrowth m (macroNetScale r)
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    0 < step ∧ step < r ∧
    ∃ (C : Circuit (Ambient (n+1)))
      (plan : K.GrowthSequence (H.regionSites V hV) (sites (H:=H) hV Y) (sites (H:=H) hV Z)),
      plan.geometric = C.pullback H.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      sites (H:=H) hV Y = H.regionSites Y isBounded_closedBall ∧
      sites (H:=H) hV Z = H.regionSites Z isBounded_closedBall ∧
      ∀ ρ : QState (Basis H.siteBasis (sites (H:=H) hV Y)), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) :=
  ground_round_preparation center H K hr hT hμ hμ' hthin (by linarith) hrange hc w hw hdiam
    (fun f hf => thinSupportCondition_of_ltqo isBounded_ball (f.configuration_stronger (by linarith))
      (fun _ hx => Or.inl hx) (self_subset_thickening hℓ _)
      (f.thickening_thin_input_subset hℓ') (hLT f hf))

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.scheduled_gate_thinning,
      ``ExtendibilityPaper.SectionTen.ground_preparation_of_standard_circuit,
      ``ExtendibilityPaper.SectionTen.ground_round_preparation,
      ``ExtendibilityPaper.SectionTen.ground_round_preparation_of_ltqo] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
