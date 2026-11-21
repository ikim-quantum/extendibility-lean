import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit
import ExtendibilityPaper.Quantum.ImmersedConstraintsSection
import ExtendibilityPaper.Geometry.TameGrowthCausalPullback

/-! # Admitted circuit provenance on a genuinely embedded source

An embedding and whole-ball containment construct the actual continuous
inverse branch. No branch, openness, or quantum realization certificate is
required from the caller.
-/
noncomputable section
open Set
namespace ExtendibilityPaper.ImmersedConstraints
open Geometry Geometry.MicroRecipe
universe u v w
variable {E : Type u} [MetricSpace E]
  {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]
  (s : Source H P)

namespace Source

/-- The literal inverse of an embedded source over a ball in its range. -/
def embeddedBallSection (he : Topology.IsEmbedding s.map) (c : E) (r : ℝ)
    (hball : Metric.ball c r ⊆ range s.map) : BallSection s c r :=
  BallSection.ofContinuousSection s c r
    (fun x => he.toHomeomorph.symm ⟨x.val,hball x.property⟩)
    (he.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    (fun x => congrArg Subtype.val
      (he.toHomeomorph.apply_symm_apply ⟨x.val,hball x.property⟩))

/-- Global injectivity identifies every genuine ball branch with the full preimage. -/
theorem ballSection_patch_eq_preimage (hi : Function.Injective s.map)
    {c : E} {r : ℝ} (b : BallSection s c r) : b.patch = s.map ⁻¹' Metric.ball c r := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change s.map (b.section y) ∈ Metric.ball c r
    rw [b.right_inverse]
    exact y.property
  · intro hx
    refine ⟨⟨s.map x,hx⟩,?_⟩
    exact hi (b.right_inverse _)

/-- All three literal gate regions agree with physical preimages. -/
theorem ballSection_sourceGate_eq_pullback (hi : Function.Injective s.map)
    {c : E} {r : ℝ} (b : BallSection s c r) (g : Gate E)
    (hg : g.support ⊆ Metric.ball c r) : b.sourceGate g = g.pullback s.map := by
  have hset (A : Set E) (hA : A ⊆ Metric.ball c r) :
      b.patch ∩ s.map ⁻¹' A = s.map ⁻¹' A := by
    rw [s.ballSection_patch_eq_preimage hi b]
    exact inter_eq_right.mpr (preimage_mono hA)
  unfold BallSection.sourceGate Gate.pullback
  congr 1
  · exact hset _ hg
  · exact hset _ (g.input_subset.trans hg)
  · exact hset _ (g.output_subset.trans hg)

end Source

/-- A whole physical reference ball inside the actual host image constructs
an admitted recipe, including the full source patch and original data buffer. -/
def embeddedAdmittedRecipe (he : Topology.IsEmbedding s.map)
    {U : Set E} {W : Set P} {R r : ℝ} {Γ : Set (Configuration E)}
    (cfg : Configuration E) (hcfg : cfg ∈ Γ) (c : E)
    (henclosed : cfg.support ⊆ Metric.ball c r)
    (hball : Metric.ball c r ⊆ s.map '' W) (hbuffer : Metric.ball c R ⊆ U) :
    AdmittedRecipe s (U := U) (R := R) W r Γ where
  query := {
    center := c
    branch := s.embeddedBallSection he c r (hball.trans (image_subset_range _ _))
    patch_subset := by
      rw [s.ballSection_patch_eq_preimage he.injective]
      intro x hx
      obtain ⟨y,hy,hyx⟩ := hball hx
      exact he.injective hyx ▸ hy
    data_admitted := hbuffer }
  configuration := cfg
  allowed := hcfg
  enclosed := henclosed

/-- Actual ambient provenance pulls back to admitted whole-branch source
provenance. The physical circuit, its layers, and its original gates are retained. -/
theorem hasAdmittedRecipeProvenance_pullback_of_embedding
    (he : Topology.IsEmbedding s.map)
    {U : Set E} {W : Set P} {R r : ℝ} {Γ : Set (Configuration E)}
    {C : Geometry.Circuit E}
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ cfg ∈ Γ, cfg.toGate = L.gate i ∧ ∃ c,
        cfg.support ⊆ Metric.ball c r ∧ Metric.ball c r ⊆ s.map '' W ∧
          Metric.ball c R ⊆ U) :
    HasAdmittedRecipeProvenance s (U := U) (R := R) W r Γ (C.pullback s.map) := by
  intro L hL i
  change L ∈ C.map (fun K => K.pullback s.map) at hL
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hL
  change Fin K.count at i
  obtain ⟨cfg,hcfg,hgate,c,henclosed,hball,hbuffer⟩ := hp K hK i
  refine ⟨embeddedAdmittedRecipe s he cfg hcfg c henclosed hball hbuffer,?_⟩
  change _ = (K.gate i).pullback s.map
  rw [← hgate]
  exact s.ballSection_sourceGate_eq_pullback he.injective _ cfg.toGate henclosed

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.Source.embeddedBallSection,
      ``ExtendibilityPaper.ImmersedConstraints.Source.ballSection_patch_eq_preimage,
      ``ExtendibilityPaper.ImmersedConstraints.Source.ballSection_sourceGate_eq_pullback,
      ``ExtendibilityPaper.ImmersedConstraints.embeddedAdmittedRecipe,
      ``ExtendibilityPaper.ImmersedConstraints.hasAdmittedRecipeProvenance_pullback_of_embedding] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
