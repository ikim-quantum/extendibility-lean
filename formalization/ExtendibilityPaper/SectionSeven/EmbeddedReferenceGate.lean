import ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniquenessCircuit
import ExtendibilityPaper.Quantum.DomainCircuit

/-!
# Uniqueness in a window from a circuit of gates at the reference radius

Manuscript reference: the quantum part of the proofs of Propositions
`prop:collar-recovery` and `prop:ball-unique-0`, for the information convex
set of Definition `def:ICS-immersed` of an embedded region.

The witness lives on a bounded window `V` and agrees with the reference on
every radius-`r` ball contained in `V`. A geometric circuit grows a closed
seed, strictly inside one such ball, into a region containing `Y`. Each gate
is a configuration of the extendible family inside a radius-`r` ball
contained in `V`. Then the visible state on `Y` is unique.

The gates have the reference radius itself, and the extendibility hypothesis
is on the family `Γ` of those gates only. No smaller gate scale occurs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open FiniteSystem Geometry Geometry.MicroRecipe GeometricCircuitRecovery

universe u v

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U V : Set E} {dataR r : ℝ}

/-- A gate certificate: a configuration of `Γ` inside a radius-`r` reference
ball contained in the window, whose data ball is available. -/
structure WindowGate (U : Set E) (dataR r : ℝ) (V : Set E) (Γ : Set (Configuration E)) where
  configuration : Configuration E
  center : E
  allowed : configuration ∈ Γ
  enclosed : configuration.support ⊆ ball center r
  inside : ball center r ⊆ V
  admitted : ball center dataR ⊆ U

variable (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
variable (hV : Bornology.IsBounded V) (Γ : Set (Configuration E))

/-- The certified gates as a finite-site configuration family on the window. -/
def gateFamily : data.ConfigurationFamily (H.regionSites V hV)
    (Admission.admittedConfigurations H U dataR Γ) (WindowGate U dataR r V Γ) where
  configuration i := i.configuration.ambientConfiguration H (isBounded_ball.subset i.enclosed)
  allowed i := ⟨i.configuration, i.allowed, i.center, i.admitted,
    i.enclosed.trans (ball_subset_ball hrR), rfl⟩
  available i := i.configuration.ambientConfiguration_support_subset H _ hV
    (i.enclosed.trans i.inside)
  center i := i.center
  data_admitted i := i.admitted
  enclosed i := i.configuration.ambientConfiguration_support_subset H _ isBounded_ball
    (i.enclosed.trans (ball_subset_ball hrR))

/-- A window witness satisfies every gate constraint. -/
theorem gateConstraints {σ : H.RegionState V hV}
    (hσ : data.IsConsistentOn V hV r hrR σ) :
    (data.configurationConstraints (gateFamily data hrR hV Γ)).IsConsistent σ :=
  BallDataOn.IsConsistentOn.configurationConstraints data hσ (gateFamily data hrR hV Γ)
    (fun i => i.inside)
    (fun i => i.configuration.ambientConfiguration_support_subset H _ isBounded_ball i.enclosed)

/-- Compile the physical circuit, layer by layer, on the spins of the window. -/
theorem exists_layerCircuit {C : Geometry.Circuit E} {Y₀ Z : Set E}
    (hC : C.Transforms Y₀ Z)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ q : WindowGate U dataR r V Γ, L.gate i = q.configuration.toGate) :
    Nonempty (BallCircuit.LayerCircuit (gateFamily data hrR hV Γ)
      (sites (H := H) hV Y₀) (sites (H := H) hV Z)) := by
  classical
  induction hC with
  | nil Y₁ => exact ⟨.nil (sites_subset hV Y₁)⟩
  | @cons L C Y₁ T Z₁ hL hC ih =>
    have hpL := fun i => hp L (by simp) i
    let query : Fin L.count → WindowGate U dataR r V Γ := fun i => (hpL i).choose
    have hgate (i : Fin L.count) : L.gate i = (query i).configuration.toGate :=
      (hpL i).choose_spec
    obtain ⟨tail⟩ := ih (fun L hL i => hp L (by simp [hL]) i)
    let step : BallCircuit.LayerStep (gateFamily data hrR hV Γ)
        (sites (H := H) hV Y₁) (sites (H := H) hV T) := {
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
      source_subset := sites_subset hV Y₁
      target_subset := sites_subset hV T
      transforms := by
        have ht := (L.transforms_iff Y₁ T).mp hL
        apply ((L.pullback H.position).transforms_iff _ _).mpr
        refine ⟨?_, ?_, ?_⟩
        · intro i x hx
          apply (mem_sites hV Y₁ x).mpr
          refine ⟨?_, ht.1 i hx⟩
          apply ((query i).enclosed.trans (query i).inside)
          have hs := (L.gate i).input_subset hx
          simpa only [hgate, Geometry.MicroRecipe.Configuration.toGate] using hs
        · intro i x hx
          exact ht.2.1 i ⟨((mem_sites hV T x).mp hx.1).2, hx.2⟩
        · intro x hx
          have hn : H.position x ∉ L.combined.support := by
            simpa only [Layer.combined, Layer.pullback, Gate.pullback, Set.mem_iUnion,
              Set.mem_preimage] using hx.2
          have hh := ht.2.2 ⟨((mem_sites hV T x).mp hx.1).2, hn⟩
          exact ⟨(mem_sites hV Y₁ x).mpr
            ⟨((mem_sites hV T x).mp hx.1).1, hh.1⟩, hx.2⟩ }
    exact ⟨.cons step tail⟩

/-- One physical channel reconstructs the target marginal of every window
witness from its source marginal. -/
theorem exists_channel_of_layerCircuit {S T : Finset H.Site}
    (c : BallCircuit.LayerCircuit (gateFamily data hrR hV Γ) S T)
    (hD : Admission.IsReferenceExtendible data Γ) :
    ∃ Φ : QChannel (Basis H.siteBasis S) (Basis H.siteBasis T),
      ∀ τ : H.RegionState V hV, data.IsConsistentOn V hV r hrR τ →
        Φ.mapState (restrictState (H := H.siteBasis) c.source_subset τ) =
          restrictState (H := H.siteBasis) c.target_subset τ := by
  obtain ⟨Φ, hΦ⟩ := c.exists_channel
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hD)
  refine ⟨Φ, fun τ hτ => ?_⟩
  have hmem : (QChannel.addTrivialAncilla.{_, 0} _).mapState τ ∈
      (data.configurationConstraints (gateFamily data hrR hV Γ)).witnessStatesWithAncilla
        PUnit.{1} := by
    change (data.configurationConstraints (gateFamily data hrR hV Γ)).IsConsistent
      ((QChannel.traceLeft _ _).mapState ((QChannel.addTrivialAncilla _).mapState τ))
    rw [QChannel.traceLeft_addTrivialAncilla_state]
    exact gateConstraints data hrR hV Γ hτ
  have h := hΦ PUnit.{1} _ hmem
  rw [QChannel.ancilla_addTrivialAncilla_state, QChannel.ancilla_addTrivialAncilla_state,
    QChannel.ancilla_addTrivialAncilla_state] at h
  exact QChannel.addTrivialAncilla_mapState_injective h

/-- The reference equation of a window witness on one tested ball. -/
theorem reference_equation {σ : H.RegionState V hV}
    (hσ : data.IsConsistentOn V hV r hrR σ) (c : E) (hc : ball c r ⊆ V)
    (hadmitted : ball c dataR ⊆ U) :
    restrictState (H := H.siteBasis)
      (H.regionSites_mono (U := ball c r) (V := V) isBounded_ball hV hc) σ =
      data.reference r hrR c hadmitted :=
  hσ ⟨c, hc, hadmitted⟩

/-- Membership in the window information convex set, in finite-site form. -/
theorem mem_informationConvexOn_iff {Y : Set E} (hY : Bornology.IsBounded Y) (hYV : Y ⊆ V)
    (ρ : H.RegionState Y hY) :
    ρ ∈ data.informationConvexOn Y V hY hV hYV r hrR ↔
      ∃ σ : H.RegionState V hV, data.IsConsistentOn V hV r hrR σ ∧
        restrictState (H := H.siteBasis) (H.regionSites_mono hY hV hYV) σ = ρ :=
  Iff.rfl

/-- A set of spins inside one tested reference ball has the same marginal in
every window witness. -/
theorem seed_marginal_eq {S : Finset H.Site} (hS : S ⊆ H.regionSites V hV)
    (seed : E) (hseed : ball seed r ⊆ V) (hadmitted : ball seed dataR ⊆ U)
    (hSseed : S ⊆ H.regionSites (ball seed r) isBounded_ball)
    {σ σ' : H.RegionState V hV}
    (hσ : data.IsConsistentOn V hV r hrR σ) (hσ' : data.IsConsistentOn V hV r hrR σ') :
    restrictState (H := H.siteBasis) hS σ = restrictState (H := H.siteBasis) hS σ' := by
  have h1 := reference_equation data hrR hV hσ seed hseed hadmitted
  have h2 := reference_equation data hrR hV hσ' seed hseed hadmitted
  have h := congrArg (restrictState (H := H.siteBasis) hSseed) (h1.trans h2.symm)
  simpa only [restrictState_trans] using h

/-- **Uniqueness in a window from a circuit at the reference radius.** A
closed seed of radius `t < r` lies in a reference ball inside the window. A
geometric circuit transforms it into a region containing `Y`, and each gate
is a configuration of the extendible family `Γ` inside a radius-`r` reference
ball contained in the window. Then at most one state on `Y` extends to a
window witness. -/
theorem informationConvexOn_subsingleton_of_physicalCircuit {Y : Set E}
    (hY : Bornology.IsBounded Y) (hYV : Y ⊆ V)
    (hD : Admission.IsReferenceExtendible data Γ)
    (seed : E) {t : ℝ} (ht : t < r) (hseed : ball seed r ⊆ V)
    (hadmitted : ball seed dataR ⊆ U)
    {C : Geometry.Circuit E} {Z : Set E} (hC : C.Transforms (closedBall seed t) Z)
    (hYZ : Y ⊆ Z)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ q : WindowGate U dataR r V Γ, L.gate i = q.configuration.toGate) :
    (data.informationConvexOn Y V hY hV hYV r hrR).Subsingleton := by
  intro ρ hρ ρ' hρ'
  obtain ⟨σ, hσ, rfl⟩ := (mem_informationConvexOn_iff data hrR hV hY hYV ρ).mp hρ
  obtain ⟨σ', hσ', rfl⟩ := (mem_informationConvexOn_iff data hrR hV hY hYV ρ').mp hρ'
  obtain ⟨c⟩ := exists_layerCircuit data hrR hV Γ hC hp
  obtain ⟨Φ, hreal⟩ := exists_channel_of_layerCircuit data hrR hV Γ c hD
  have hseedSites : sites (H := H) hV (closedBall seed t) ⊆
      H.regionSites (ball seed r) isBounded_ball := by
    intro x hx
    apply (H.mem_regionSites _ _ x).mpr
    exact closedBall_subset_ball ht ((mem_sites hV _ x).mp hx).2
  have hsource := seed_marginal_eq data hrR hV c.source_subset seed hseed hadmitted
    hseedSites hσ hσ'
  have htarget : restrictState (H := H.siteBasis) c.target_subset σ =
      restrictState (H := H.siteBasis) c.target_subset σ' := by
    rw [← hreal σ hσ, ← hreal σ' hσ', hsource]
  have hYsites : H.regionSites Y hY ⊆ sites (H := H) hV Z := by
    intro x hx
    have hxY := (H.mem_regionSites _ _ x).mp hx
    exact (mem_sites hV Z x).mpr ⟨hYV hxY, hYZ hxY⟩
  have h := congrArg (restrictState (H := H.siteBasis) hYsites) htarget
  simpa only [restrictState_trans] using h

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.gateFamily,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.gateConstraints,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.exists_layerCircuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.exists_channel_of_layerCircuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.reference_equation,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.seed_marginal_eq,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.informationConvexOn_subsingleton_of_physicalCircuit] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
