import ExtendibilityPaper.SectionTen.AbstractCompletionWindow

/-! Preparation of the reduced density matrix from LTQO and spherical LTQO
(second item after Lemma 10.17).

For every standard pair in the scheduled family, the LTQO tests on the
windows of a smooth replacement give local extendibility of the marginal of
the global ground state. This is the microscopic hypothesis of the
sequential reference-state circuit, so the tests on all scheduled pairs give
the linear-depth preparation of the reduced density matrix on round balls.
No auxiliary sites are assumed. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem PatchCircuit Geometry Geometry.TameGrowth Geometry.RoundBall
open GeometricCircuitRecovery Set Metric
open Geometry.MicroRecipe (HalfLipschitzPair standardScheduledConfigurations)

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- The finite list of tests for one pair on the windows of a smooth disk
`F`: with `D̃Ẽ` the `4ℓ`-neighborhood of the upper patch and `X(x)` the sites
of `(D̃Ẽ)^{+x}`, finitely many terms, commutation and zero energy of the
global state on `X(L+ℓ)`, LTQO of `X(x)` in `X(x+ℓ)` for `x = L-2ℓ, L-ℓ, L`,
and `(D̃Ẽ, ℓ, L-2ℓ)`-spherical LTQO. -/
def ReplacementLTQOTests {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 2*ℓ ≤ L) (F : SmoothDiskEmbedding (n+1))
    (σ : GlobalState S.siteBasis) : Prop :=
  let g := F.configuration (Fin.last n) (4*ℓ)
  let hT := F.discardedSide_isBounded (Fin.last n) (4*ℓ)
  let X := radialSites S g.discardedSide hT
  let S₀ := S.regionSites g.discardedSide hT
  Finite {i // K.support i ⊆ X (L+ℓ)} ∧
  K.CommutingOn (X (L+ℓ)) ∧ K.ZeroEnergy (σ.state (X (L+ℓ))) ∧
  K.LTQO (radialSites_mono S hT (show L-2*ℓ ≤ L-ℓ by linarith)) ∧
  K.LTQO (radialSites_mono S hT (show L-ℓ ≤ L by linarith)) ∧
  K.LTQO (radialSites_mono S hT (show L ≤ L+ℓ by linarith)) ∧
  SphericalLTQO K
    (Finset.sdiff_subset_sdiff_right (X L) (radialSites_mono S hT (show ℓ ≤ L-ℓ by linarith)))
    (Finset.sdiff_subset_sdiff_right (X L) (base_subset_radial S hT hℓ))
    (Finset.sdiff_subset : X L \ S₀ ⊆ X L)
    (radialSites_mono S hT (show L ≤ L+ℓ by linarith))

/-- **LTQO and spherical LTQO give the microscopic hypothesis.** If every
scheduled pair has a smooth replacement passing the tests, the global ground
state is locally extendible on the scheduled family. -/
theorem microExtendible_of_replacement_ltqo [NeZero n] {ℓ rH r micro : ℝ} (hℓ : 0 < ℓ)
    (hrH : rH ≤ ℓ) (hμ : 0 < micro) (hμr : micro ≤ r/2)
    (hthick : 8*ℓ ≤ rawRecipeReplacementConstant n*micro)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ rH)
    (σ : GlobalState S.siteBasis)
    (htests : ∀ f : HalfLipschitzPair n r,
      f.configuration micro ∈ standardScheduledConfigurations (n+1) micro r →
      ∃ (F : SmoothDiskEmbedding (n+1)) (L : ℝ) (hL : 2*r ≤ L-3*ℓ),
        IsSmoothReplacement F f micro ∧
        ReplacementLTQOTests S K hℓ (by linarith : 2*ℓ ≤ L) F σ) :
    MicroExtendible S σ micro r := by
  apply microExtendible_of_standard_pairs
  intro f hf
  obtain ⟨F, L, hL, hF, hfin, hc, hz, q₀, q₁, q₂, qs⟩ := htests f hf
  have := hfin
  exact replacement_pair_extendible_abstract S K hℓ hrH hμ hμr hthick hL f F hF hdiam σ
    hc hz q₀ q₁ q₂ qs

/-- **Sequential preparation of the reduced density matrix from LTQO and
spherical LTQO.** Under the tests on every scheduled pair, the circuit of
recovery channels has `(1+⌈(target-r)/step⌉)·m` parallel layers, uses each
site in at most `9m` layers and gates, and maps the marginal of the global
ground state on the seed ball to its marginal on the target ball. -/
theorem density_preparation_of_replacement_ltqo [NeZero n] (center : Ambient (n+1))
    {ℓ rH r micro target : ℝ} (hℓ : 0 < ℓ) (hrH : rH ≤ ℓ) (hr : 0 < r) (hT : r ≤ target)
    (hμ : 0 < micro) (hμ' : micro ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hthick : 8*ℓ ≤ rawRecipeReplacementConstant n*micro)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (S.position x) (S.position y) ≤ rH)
    (σ : GlobalState S.siteBasis)
    (htests : ∀ f : HalfLipschitzPair n r,
      f.configuration micro ∈ standardScheduledConfigurations (n+1) micro r →
      ∃ (F : SmoothDiskEmbedding (n+1)) (L : ℝ) (hL : 2*r ≤ L-3*ℓ),
        IsSmoothReplacement F f micro ∧
        ReplacementLTQOTests S K hℓ (by linarith : 2*ℓ ≤ L) F σ) :
    let m := packingBound (n+1) 32
    let step := scheduleGrowth m (macroNetScale r)
    let Γ := standardScheduledConfigurations (n+1) micro r
    let V := ball center (target+2*r)
    let hV : Bornology.IsBounded V := isBounded_ball
    let Y := closedBall center (r-step)
    let Z := closedBall center target
    0 < step ∧ step < r ∧
    ∃ (C : Circuit (Ambient (n+1)))
      (plan : LayerPlan.Sequence (constraints hV (σ.state (S.regionSites V hV)) Γ)
        (sites (H:=S) hV Y) (sites (H:=S) hV Z)),
      plan.geometric = C.pullback S.position ∧
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      sites (H:=S) hV Y = S.regionSites Y isBounded_closedBall ∧
      sites (H:=S) hV Z = S.regionSites Z isBounded_closedBall ∧
      plan.channel.mapState (σ.state (sites (H:=S) hV Y)) = σ.state (sites (H:=S) hV Z) ∧
      (∀ i, siteActivity plan.geometric i ≤ 9*m) ∧
      (∀ i, plan.gateUses i ≤ 9*m) := by
  intro m step Γ V hV Y Z
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  have hμr : micro ≤ r/2 := hμ'.trans (by
    rw [div_le_div_iff_of_pos_left hr (by positivity) (by norm_num)]
    nlinarith)
  have hg := microExtendible_of_replacement_ltqo S K hℓ hrH hμ hμr hthick hdiam σ htests
  obtain ⟨hs, hs', C, plan, hgeo, hlen, hgates, _, hY, hZ, hch, _, hsite, huse, _⟩ :=
    round_preparation_sequential center S σ hg hr hT hμ hμ'
  exact ⟨hs, hs', C, plan, hgeo, hlen, hgates, hY, hZ, hch, hsite, huse⟩

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.microExtendible_of_replacement_ltqo,
      ``ExtendibilityPaper.SectionTen.density_preparation_of_replacement_ltqo] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
