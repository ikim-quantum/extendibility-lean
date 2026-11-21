import ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness
import ExtendibilityPaper.Quantum.BallCircuit
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery
import ExtendibilityPaper.Quantum.TameTrivialAncilla

/-!
# Uniqueness on a bounded region from a physical circuit at the reference scale

Manuscript reference: the quantum part of the proofs of Propositions
`prop:collar-recovery` and `prop:ball-unique-0`.

The region `Y`, its neighbourhood `Y⁺ = B_{2r}(Y)` and the gates are sets of
the ambient space; the tensor factors are the physical spins. A geometric
circuit grows a closed seed, strictly inside one reference ball meeting `Y`,
into `Y`. Each gate is a configuration of the extendible family inside a
radius-`r` reference ball that meets `Y`. Then the information convex set of
Definition `def:ICS` has at most one state.

The gates here have the reference radius `r` itself. The existence of such a
circuit for the slices of `prop:ball-unique-0` is the content of Theorem
`thm:geom_circuit` at curvature radius `r`, which this library proves only at
a larger curvature radius. `EmbeddedIsotopyUniqueness` therefore runs its
gates at a smaller working scale.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open FiniteSystem Geometry Geometry.MicroRecipe GeometricCircuitRecovery

universe u v

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {dataR r : ℝ}

/-- The physical partial trace between bounded regions is the finite-site
restriction to the smaller set of spins. -/
theorem restriction_mapState {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) (h : A ⊆ B) (σ : H.RegionState B hB) :
    (H.restriction hA hB h).mapState σ =
      restrictState (H := H.siteBasis) (H.regionSites_mono hA hB h) σ := rfl

/-- A gate certificate: a configuration of `Γ` inside a radius-`r` reference
ball of `Γ₁(Y)`, whose data ball is available. -/
structure GateQuery (U : Set E) (dataR r : ℝ) (Y : Set E) (Γ : Set (Configuration E)) where
  configuration : Configuration E
  center : E
  allowed : configuration ∈ Γ
  enclosed : configuration.support ⊆ ball center r
  meets : (ball center r ∩ Y).Nonempty
  admitted : ball center dataR ⊆ U

variable (data : BallDataOn H U dataR) (hrR : r ≤ dataR) (Y : Set E)
variable (hY : Bornology.IsBounded Y) (Γ : Set (Configuration E))

/-- The certified gates as a finite-site configuration family on `Y⁺`. -/
def gateFamily : data.ConfigurationFamily (H.regionSites (thickening (2*r) Y) (hY.thickening (δ := 2*r)))
    (Admission.admittedConfigurations H U dataR Γ) (GateQuery U dataR r Y Γ) where
  configuration i := i.configuration.ambientConfiguration H (isBounded_ball.subset i.enclosed)
  allowed i := ⟨i.configuration, i.allowed, i.center, i.admitted,
    i.enclosed.trans (ball_subset_ball hrR), rfl⟩
  available i := i.configuration.ambientConfiguration_support_subset H _ (hY.thickening (δ := 2*r))
    (i.enclosed.trans (ball_subset_thickening_of_meets i.meets))
  center i := i.center
  data_admitted i := i.admitted
  enclosed i := i.configuration.ambientConfiguration_support_subset H _ isBounded_ball
    (i.enclosed.trans (ball_subset_ball hrR))

/-- A witness of Definition `def:ICS` satisfies every gate constraint: the
gate lies in one reference ball of `Γ₁(Y)`. -/
theorem IsWitness.gateConstraints
    {σ : H.RegionState (thickening (2*r) Y) (hY.thickening (δ := 2*r))}
    (hσ : IsWitness data r hrR Y hY σ) :
    (data.configurationConstraints (gateFamily data hrR Y hY Γ)).IsConsistent σ := by
  unfold LocalConstraints.IsConsistent ExtendibilityPaper.BallDataOn.configurationConstraints
  intro i
  have hq := hσ i.center i.meets i.admitted
  rw [restriction_mapState] at hq
  have hpatch : (i.configuration.ambientConfiguration H
      (isBounded_ball.subset i.enclosed)).support ⊆
      H.regionSites (ball i.center r) isBounded_ball :=
    i.configuration.ambientConfiguration_support_subset H _ isBounded_ball i.enclosed
  have hh := congrArg (restrictState (H := H.siteBasis) hpatch) hq
  have hre : data.reference r hrR i.center i.admitted =
      restrictState (H := H.siteBasis)
        (H.regionSites_mono (U := ball i.center r) (V := ball i.center dataR)
          isBounded_ball isBounded_ball (ball_subset_ball hrR))
        (data.state i.center i.admitted) := rfl
  rw [hre] at hh
  simpa only [restrictState_trans, BallDataOn.finiteMarginal, gateFamily] using hh

/-- Compile the physical circuit, layer by layer, on the spins of `Y⁺`. -/
theorem exists_layerCircuit {C : Geometry.Circuit E} {Y₀ Z : Set E}
    (hC : C.Transforms Y₀ Z)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ q : GateQuery U dataR r Y Γ, L.gate i = q.configuration.toGate) :
    Nonempty (BallCircuit.LayerCircuit (gateFamily data hrR Y hY Γ)
      (sites (H := H) (hY.thickening (δ := 2*r)) Y₀) (sites (H := H) (hY.thickening (δ := 2*r)) Z)) := by
  classical
  induction hC with
  | nil Y₁ => exact ⟨.nil (sites_subset (hY.thickening (δ := 2*r)) Y₁)⟩
  | @cons L C Y₁ T Z₁ hL hC ih =>
    have hpL := fun i => hp L (by simp) i
    let query : Fin L.count → GateQuery U dataR r Y Γ := fun i => (hpL i).choose
    have hgate (i : Fin L.count) : L.gate i = (query i).configuration.toGate :=
      (hpL i).choose_spec
    obtain ⟨tail⟩ := ih (fun L hL i => hp L (by simp [hL]) i)
    let step : BallCircuit.LayerStep (gateFamily data hrR Y hY Γ)
        (sites (H := H) (hY.thickening (δ := 2*r)) Y₁) (sites (H := H) (hY.thickening (δ := 2*r)) T) := {
      layer := L.pullback H.position
      query := query
      support_eq := fun i => by
        ext x
        change x ∈ ((query i).configuration.ambientConfiguration H _).support ↔
          H.position x ∈ (L.gate i).support
        rw [hgate]
        exact (query i).configuration.mem_ambientConfiguration_support H _ x
      input_eq := fun i => by
        ext x
        change x ∈ ((query i).configuration.ambientConfiguration H _).input ↔
          H.position x ∈ (L.gate i).input
        rw [hgate]
        exact (query i).configuration.mem_ambientConfiguration_input H _ x
      output_eq := fun i => by
        ext x
        change x ∈ ((query i).configuration.ambientConfiguration H _).output ↔
          H.position x ∈ (L.gate i).output
        rw [hgate]
        exact (query i).configuration.mem_ambientConfiguration_output H _ x
      source_subset := sites_subset (hY.thickening (δ := 2*r)) Y₁
      target_subset := sites_subset (hY.thickening (δ := 2*r)) T
      transforms := by
        have ht := (L.transforms_iff Y₁ T).mp hL
        apply ((L.pullback H.position).transforms_iff _ _).mpr
        refine ⟨?_, ?_, ?_⟩
        · intro i x hx
          apply (mem_sites (hY.thickening (δ := 2*r)) Y₁ x).mpr
          refine ⟨?_, ht.1 i hx⟩
          apply ((query i).enclosed.trans (ball_subset_thickening_of_meets (query i).meets))
          have hs := (L.gate i).input_subset hx
          simpa only [hgate, Geometry.MicroRecipe.Configuration.toGate] using hs
        · intro i x hx
          exact ht.2.1 i ⟨((mem_sites (hY.thickening (δ := 2*r)) T x).mp hx.1).2, hx.2⟩
        · intro x hx
          have hn : H.position x ∉ L.combined.support := by
            simpa only [Layer.combined, Layer.pullback, Gate.pullback, Set.mem_iUnion,
              Set.mem_preimage] using hx.2
          have hh := ht.2.2 ⟨((mem_sites (hY.thickening (δ := 2*r)) T x).mp hx.1).2, hn⟩
          exact ⟨(mem_sites (hY.thickening (δ := 2*r)) Y₁ x).mpr
            ⟨((mem_sites (hY.thickening (δ := 2*r)) T x).mp hx.1).1, hh.1⟩, hx.2⟩ }
    exact ⟨.cons step tail⟩

/-- One physical channel reconstructs the target marginal of every witness
of Definition `def:ICS` from its source marginal. -/
theorem exists_channel_of_layerCircuit {S T : Finset H.Site}
    (c : BallCircuit.LayerCircuit (gateFamily data hrR Y hY Γ) S T)
    (hD : Admission.IsReferenceExtendible data Γ) :
    ∃ Φ : QChannel (Basis H.siteBasis S) (Basis H.siteBasis T),
      ∀ τ : H.RegionState (thickening (2*r) Y) (hY.thickening (δ := 2*r)),
        IsWitness data r hrR Y hY τ →
        Φ.mapState (restrictState (H := H.siteBasis) c.source_subset τ) =
          restrictState (H := H.siteBasis) c.target_subset τ := by
  obtain ⟨Φ, hΦ⟩ := c.exists_channel
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hD)
  refine ⟨Φ, fun τ hτ => ?_⟩
  have hmem : (QChannel.addTrivialAncilla.{_, 0} _).mapState τ ∈
      (data.configurationConstraints (gateFamily data hrR Y hY Γ)).witnessStatesWithAncilla
        PUnit.{1} := by
    change (data.configurationConstraints (gateFamily data hrR Y hY Γ)).IsConsistent
      ((QChannel.traceLeft _ _).mapState ((QChannel.addTrivialAncilla _).mapState τ))
    rw [QChannel.traceLeft_addTrivialAncilla_state]
    exact hτ.gateConstraints data hrR Y hY Γ
  have h := hΦ PUnit.{1} _ hmem
  rw [QChannel.ancilla_addTrivialAncilla_state, QChannel.ancilla_addTrivialAncilla_state,
    QChannel.ancilla_addTrivialAncilla_state] at h
  exact QChannel.addTrivialAncilla_mapState_injective h

/-- A closed seed strictly inside a reference ball of `Γ₁(Y)` has the same
marginal in every witness, including spins on the boundary of the seed. -/
theorem seed_marginal_eq {S : Finset H.Site}
    (hS : S ⊆ H.regionSites (thickening (2*r) Y) (hY.thickening (δ := 2*r)))
    (seed : E) (hseed : (ball seed r ∩ Y).Nonempty) (hadmitted : ball seed dataR ⊆ U)
    (hSseed : S ⊆ H.regionSites (ball seed r) isBounded_ball)
    {σ σ' : H.RegionState (thickening (2*r) Y) (hY.thickening (δ := 2*r))}
    (hσ : IsWitness data r hrR Y hY σ) (hσ' : IsWitness data r hrR Y hY σ') :
    restrictState (H := H.siteBasis) hS σ = restrictState (H := H.siteBasis) hS σ' := by
  have h1 := hσ seed hseed hadmitted
  have h2 := hσ' seed hseed hadmitted
  rw [restriction_mapState] at h1 h2
  have h := congrArg (restrictState (H := H.siteBasis) hSseed) (h1.trans h2.symm)
  simpa only [restrictState_trans] using h

/-- **Uniqueness from a physical circuit at the reference scale.** A closed
seed of radius `t < r` lies in one reference ball meeting `Y`. A geometric
circuit transforms it into `Y`, and each gate is a configuration of the
extendible family `Γ` inside a radius-`r` reference ball that meets `Y`.
Then `IC(Y)` of Definition `def:ICS` has at most one state. -/
theorem informationConvex_subsingleton_of_physicalCircuit (hr : 0 < r)
    (hD : Admission.IsReferenceExtendible data Γ)
    (seed : E) {t : ℝ} (ht : t < r) (hseed : (ball seed r ∩ Y).Nonempty)
    (hadmitted : ball seed dataR ⊆ U)
    {C : Geometry.Circuit E} (hC : C.Transforms (closedBall seed t) Y)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ q : GateQuery U dataR r Y Γ, L.gate i = q.configuration.toGate) :
    (informationConvex data hr hrR Y hY).Subsingleton := by
  rintro ρ ⟨σ, hσ, rfl⟩ ρ' ⟨σ', hσ', rfl⟩
  obtain ⟨c⟩ := exists_layerCircuit data hrR Y hY Γ hC hp
  obtain ⟨Φ, hreal⟩ := exists_channel_of_layerCircuit data hrR Y hY Γ c hD
  have hseedSites : sites (H := H) (hY.thickening (δ := 2*r)) (closedBall seed t) ⊆
      H.regionSites (ball seed r) isBounded_ball := by
    intro x hx
    apply (H.mem_regionSites _ _ x).mpr
    exact closedBall_subset_ball ht ((mem_sites (hY.thickening (δ := 2*r)) _ x).mp hx).2
  have hsource := seed_marginal_eq data hrR Y hY c.source_subset seed hseed hadmitted
    hseedSites hσ hσ'
  have htarget : restrictState (H := H.siteBasis) c.target_subset σ =
      restrictState (H := H.siteBasis) c.target_subset σ' := by
    rw [← hreal σ hσ, ← hreal σ' hσ', hsource]
  have hYsites : H.regionSites Y hY ⊆ sites (H := H) (hY.thickening (δ := 2*r)) Y := by
    intro x hx
    have hxY := (H.mem_regionSites _ _ x).mp hx
    exact (mem_sites (hY.thickening (δ := 2*r)) Y x).mpr
      ⟨self_subset_thickening (by positivity) Y hxY, hxY⟩
  have h := congrArg (restrictState (H := H.siteBasis) hYsites) htarget
  rw [restriction_mapState, restriction_mapState]
  simpa only [restrictState_trans] using h

end ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.gateFamily,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.IsWitness.gateConstraints,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.exists_layerCircuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.exists_channel_of_layerCircuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.seed_marginal_eq,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton_of_physicalCircuit] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
