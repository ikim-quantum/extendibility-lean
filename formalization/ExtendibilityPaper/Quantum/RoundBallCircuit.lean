import ExtendibilityPaper.Quantum.RoundBallSource
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit

/-!
# Physical circuits on the actual completed round-ball source

Each physical gate is supplied by its literal microscopic configuration,
whose whole support lies in an admitted physical ball inside the host.
Global injectivity of the completed round-ball map identifies the selected
ball branch with the full physical preimage. The resulting source circuit
therefore retains the original layers and gates, and the existing compiler
produces its quantum channel from the original local extendibility axiom.
-/

noncomputable section
open Set

namespace ExtendibilityPaper.RoundBallSource

open Geometry Geometry.MicroRecipe ImmersedConstraints WorkingCollar FiniteSystem

universe u
variable {d : ℕ} [NeZero d]

/-- Full geometric provenance for a physical circuit, before extracting
finite sites or choosing source coordinates. -/
def HasPhysicalRecipeProvenance (U V : Set (Ambient d)) (R r : ℝ)
    (Γ : Set (Configuration (Ambient d))) (C : Geometry.Circuit (Ambient d)) : Prop :=
  ∀ L ∈ C, ∀ i : Fin L.count,
    ∃ cfg ∈ Γ, cfg.toGate = L.gate i ∧
      ∃ q, cfg.support ⊆ Metric.ball q r ∧ Metric.ball q r ⊆ V ∧ Metric.ball q R ⊆ U

/-- On this globally injective source, an entire gate supported in one
ball has exactly its full physical preimage as the branch gate. -/
theorem sourceGate_eq_pullback (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ)
    {q : Ambient d} {r : ℝ}
    (b : BallSection (completedSource H center S hS a) q r)
    (g : Geometry.Gate (Ambient d)) (hg : g.support ⊆ Metric.ball q r) :
    b.sourceGate g = g.pullback (completedSource H center S hS a).map := by
  have hset (A : Set (Ambient d)) (hA : A ⊆ Metric.ball q r) :
      b.patch ∩ (completedSource H center S hS a).map ⁻¹' A =
        (completedSource H center S hS a).map ⁻¹' A := by
    rw [any_ballSection_patch H center S hS a b]
    exact inter_eq_right.mpr (preimage_mono hA)
  unfold BallSection.sourceGate Geometry.Gate.pullback
  congr 1
  · exact hset _ hg
  · exact hset _ (g.input_subset.trans hg)
  · exact hset _ (g.output_subset.trans hg)

/-- One actual physical configuration gives a canonical admitted branch
recipe on the completed round-ball source. -/
def admittedRecipeOfPhysical (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (hV : V ⊆ Metric.closedBall center (S+a))
    (cfg : Configuration (Ambient d)) (hcfg : cfg ∈ Γ) (q : Ambient d)
    (henclosed : cfg.support ⊆ Metric.ball q r) (hball : Metric.ball q r ⊆ V)
    (hadmitted : Metric.ball q R ⊆ U) :
    AdmittedRecipe (completedSource H center S hS a) (U:=U) (R:=R)
      ((completedSource H center S hS a).map ⁻¹' V) r Γ where
  query := {
    center := q
    branch := ballSection H center S hS a ha q r (hball.trans hV)
    patch_subset := by
      rw [ballSection_patch H center S hS a ha q r (hball.trans hV)]
      exact preimage_mono hball
    data_admitted := hadmitted }
  configuration := cfg
  allowed := hcfg
  enclosed := henclosed

theorem admittedRecipeOfPhysical_sourceGate (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (hV : V ⊆ Metric.closedBall center (S+a))
    (cfg : Configuration (Ambient d)) (hcfg : cfg ∈ Γ) (q : Ambient d)
    (henclosed : cfg.support ⊆ Metric.ball q r) (hball : Metric.ball q r ⊆ V)
    (hadmitted : Metric.ball q R ⊆ U) :
    let recipe := admittedRecipeOfPhysical H center S hS a ha hV cfg hcfg q
      henclosed hball hadmitted
    recipe.query.branch.sourceGate recipe.configuration.toGate =
      cfg.toGate.pullback (completedSource H center S hS a).map :=
  sourceGate_eq_pullback H center S hS a
    (ballSection H center S hS a ha q r (hball.trans hV)) cfg.toGate henclosed

/-- Actual physical recipe provenance pulls back to the canonical admitted
source provenance without additional finite-site matching premises. -/
theorem hasAdmittedRecipeProvenance_pullback (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (hV : V ⊆ Metric.closedBall center (S+a)) {C : Geometry.Circuit (Ambient d)}
    (hp : HasPhysicalRecipeProvenance U V R r Γ C) :
    HasAdmittedRecipeProvenance (completedSource H center S hS a) (U:=U) (R:=R)
      ((completedSource H center S hS a).map ⁻¹' V) r Γ
      (C.pullback (completedSource H center S hS a).map) := by
  intro L hL i
  change L ∈ C.map (fun K => K.pullback (completedSource H center S hS a).map) at hL
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hL
  change Fin K.count at i
  obtain ⟨cfg,hcfg,hgate,q,henclosed,hball,hadmitted⟩ := hp K hK i
  refine ⟨admittedRecipeOfPhysical H center S hS a ha hV cfg hcfg q
    henclosed hball hadmitted, ?_⟩
  change _ = (K.gate i).pullback (completedSource H center S hS a).map
  rw [← hgate]
  exact admittedRecipeOfPhysical_sourceGate H center S hS a ha hV cfg hcfg q
    henclosed hball hadmitted

/-- Compile a literal physical circuit on the completed round-ball source.
The source regions are the exact preimages of its physical endpoints. -/
def compilePhysicalCircuit (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (data : BallDataOn H U R) (hV : V ⊆ Metric.closedBall center (S+a))
    {C : Geometry.Circuit (Ambient d)} {Y Z : Set (Ambient d)}
    (hC : C.Transforms Y Z) (hp : HasPhysicalRecipeProvenance U V R r Γ C)
    (hY : Y ⊆ V) (hZ : Z ⊆ V) :
    (admittedRecipeFamily (completedSource H center S hS a) data
      ((completedSource H center S hS a).map ⁻¹' V) r Γ).SourceLayerCircuit
      ((completedSource H center S hS a).map ⁻¹' Y)
      ((completedSource H center S hS a).map ⁻¹' Z) :=
  compileAdmittedCircuit (completedSource H center S hS a) data
    (hC.pullback (completedSource H center S hS a).map)
    (hasAdmittedRecipeProvenance_pullback H center S hS a ha hV hp)
    (preimage_mono hY) (preimage_mono hZ)

@[simp] theorem compilePhysicalCircuit_geometric (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (data : BallDataOn H U R) (hV : V ⊆ Metric.closedBall center (S+a))
    {C : Geometry.Circuit (Ambient d)} {Y Z : Set (Ambient d)}
    (hC : C.Transforms Y Z) (hp : HasPhysicalRecipeProvenance U V R r Γ C)
    (hY : Y ⊆ V) (hZ : Z ⊆ V) :
    (compilePhysicalCircuit H center S hS a ha data hV hC hp hY hZ).geometric =
      C.pullback (completedSource H center S hS a).map :=
  compileAdmittedCircuit_geometric _ _ _ _ _ _

/-- One channel realizes this physical circuit for every compatible positive
host witness and every spectator, using only the original admission axiom. -/
theorem exists_channel_of_physicalCircuit (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    {U V : Set (Ambient d)} {R r : ℝ} {Γ : Set (Configuration (Ambient d))}
    (data : BallDataOn H U R) (hV : V ⊆ Metric.closedBall center (S+a))
    {C : Geometry.Circuit (Ambient d)} {Y Z : Set (Ambient d)}
    (hC : C.Transforms Y Z) (hp : HasPhysicalRecipeProvenance U V R r Γ C)
    (hY : Y ⊆ V) (hZ : Z ⊆ V) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    let s := completedSource H center S hS a
    ∃ Φ : QChannel (s.RegionBasis (s.map ⁻¹' Y)) (s.RegionBasis (s.map ⁻¹' Z)),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((constraints s data (s.map ⁻¹' V) r hr).witnessStatesWithAncilla A)
          ((s.restriction (preimage_mono hY)).ancilla A)
          ((s.restriction (preimage_mono hZ)).ancilla A) (Φ.ancilla A) :=
  (compilePhysicalCircuit H center S hS a ha data hV hC hp hY hZ).exists_channel hr hdata

end ExtendibilityPaper.RoundBallSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.RoundBallSource.sourceGate_eq_pullback,
      ``ExtendibilityPaper.RoundBallSource.admittedRecipeOfPhysical,
      ``ExtendibilityPaper.RoundBallSource.admittedRecipeOfPhysical_sourceGate,
      ``ExtendibilityPaper.RoundBallSource.hasAdmittedRecipeProvenance_pullback,
      ``ExtendibilityPaper.RoundBallSource.compilePhysicalCircuit,
      ``ExtendibilityPaper.RoundBallSource.compilePhysicalCircuit_geometric,
      ``ExtendibilityPaper.RoundBallSource.exists_channel_of_physicalCircuit] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
