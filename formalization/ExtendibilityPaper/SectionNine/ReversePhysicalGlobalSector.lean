import ExtendibilityPaper.SectionNine.ReversePhysicalFiniteRadius
import ExtendibilityPaper.Quantum.GeometricFiniteSource
import ExtendibilityPaper.Quantum.MicroRecipeWindow

/-! Localize a global separate bridge state to any bounded data domain.
Both annular vacuum matrices remain the specified physical marginals. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Set Metric ImmersedConstraints Geometry.MicroRecipe FiniteSystem
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    [TopologicalSpace X] [CompactSpace X] (s : Source H X) (σ : GlobalState H.siteBasis)
    {U : Set E} (hU : Bornology.IsBounded U)

private theorem global_restriction {D : Set E} (hDU : D⊆U) :
    (H.restriction (hU.subset hDU) hU hDU).mapState (σ.state (H.regionSites U hU)) =
      σ.state (H.regionSites D (hU.subset hDU)) := by
  simpa only [AmbientSpinSystem.restriction,restrictState] using σ.consistent (H.regionSites_mono (hU.subset hDU) hU hDU)

theorem global_to_source {L : Set X} (hi : InjOn s.map L) (hu : s.map '' L⊆U) :
    (FiniteEmbeddedWitness.toSource s hi hU hu).mapState (σ.state (H.regionSites U hU)) =
      (FiniteEmbeddedWitness.fromPhysical s hi (hU.subset hu)).mapState (σ.state (H.regionSites (s.map '' L) (hU.subset hu))) := by
  rw [FiniteEmbeddedWitness.toSource,QChannel.mapState_comp,global_restriction]

theorem global_separate_subset_finite {R r : ℝ} {W V L T : Set X} (hv : V⊆W) (hr : r≤R)
    (hl : L⊆V) (ht : T⊆V) (τ : s.State) :
    SigmaSeparate s (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ) hv hr hl ht τ ⊆
      SigmaSeparate s (BallDataOn.ofFiniteState (R:=R) hU (σ.state (H.regionSites U hU))) hv hr hl ht τ := by
  rintro _ ⟨⟨η,hη,he⟩,hL,hT⟩
  refine ⟨⟨η,?_,he⟩,hL,hT⟩
  intro q
  let orig : ReferenceQuery s univ W R r := ⟨q.center,q.branch,q.patch_subset,subset_univ _⟩
  apply (hη orig).trans
  change q.branch.reference _ _ _=q.branch.reference _ _ _
  apply congrArg q.branch.fromPhysical.mapState
  unfold BallDataOn.reference BallDataOn.regionReference BallDataOn.ofFiniteState BallDataOn.ofGlobalState
  exact (congrArg (H.restriction isBounded_ball isBounded_ball (ball_subset_ball hr)).mapState
    (global_restriction σ hU q.data_admitted)).symm

theorem finiteLocal_of_global (Γ : Set (Configuration E))
    (localA : ∀ q∈Γ,∀ hb : Bornology.IsBounded q.support,(q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    FiniteSource.IsExtendible hU (σ.state (H.regionSites U hU)) Γ := by
  intro q hq hs
  exact ((q.ambientConfiguration H (hU.subset hs)).referenceExtendible_global_iff H.siteBasis σ
    (q.ambientConfiguration_support_subset H (hU.subset hs) hU hs)).mpr (localA q hq (hU.subset hs))

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.global_to_source,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.global_separate_subset_finite,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.finiteLocal_of_global] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
