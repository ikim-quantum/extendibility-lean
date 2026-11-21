import ExtendibilityPaper.Quantum.SelectedSubsourceReadout
import ExtendibilityPaper.Quantum.FixedAnnulusBufferedUniqueness

/-!
# Agreement of actual embedded annular readouts

Two positive host states give actual selected witnesses on the same tame
subsource. Agreement of their complete joint fixed-collar readouts then
determines the entire subsource state. Uniqueness is derived from raw local
extendibility, a buffered deformation, and an admitted terminal circuit;
it is not supplied as a quantum certificate. The terminal circuit and
geometric witness inclusions remain explicit geometric inputs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SelectedSubsourceAgreement
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA z z'
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (data : BallDataOn H U R)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U}
variable {C : Geometry.Circuit (WorkingCollar.Completion b (8*r))}
variable (hC : C.Transforms
  (WorkingCollar.original b (8*r) '' (Region.collar F q.val).region)
  (WorkingCollar.visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H q.val.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale))
  (U:=U) (R:=R) (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
variable (γ : Path p q)
variable {P : Type z} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type z'} [TopologicalSpace Q] [CompactSpace Q]
variable {t : Source H P} {t' : Source H Q}
variable (e : SourceEmbedding
  (workingSource H p.val.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale)) t)
variable (f : SourceEmbedding
  (workingSource H p.val.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale)) t')
variable (he : IsEmbedding e.map) (hf : IsEmbedding f.map)
include hmicro hsmall hdata hC hp γ he hf

/-- Both full selected witnesses are pulled from the actual hosts. Their
shared joint collar state determines the entire embedded annular state. -/
theorem channel_eq_of_same_fixed_readout {V W : Set P} {V' W' : Set Q}
    (hVW : V⊆W) (hV'W' : V'⊆W')
    (hV : e.map '' WorkingCollar.visibleRegion b (8*r) ⊆ V)
    (hV' : f.map '' WorkingCollar.visibleRegion b (8*r) ⊆ V')
    (hW : e.map '' WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r) ⊆ W)
    (hW' : f.map '' WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r) ⊆ W')
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis V)) (σ : QState (A × t'.RegionBasis V'))
    (hρ : ρ ∈ (constraints t data W r (MainScales.constants_reference_le_data hr hscale)).informationConvexWithAncilla A
      (t.regionSites_mono hVW))
    (hσ : σ ∈ (constraints t' data W' r (MainScales.constants_reference_le_data hr hscale)).informationConvexWithAncilla A
      (t'.regionSites_mono hV'W'))
    (hfixed : ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
      (((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ) =
      ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
        (((SelectedSubsourceReadout.channel f hV').ancilla A).mapState σ)) :
    ((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ =
      ((SelectedSubsourceReadout.channel f hV').ancilla A).mapState σ := by
  apply FixedAnnulusBufferedUniqueness.fixed_readout_injOn_along_path
    F data hr hmicro hsmall hscale hdata hC hp γ A
  · exact SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla
      e fixed he data hV hVW hW hr (MainScales.constants_reference_le_data hr hscale)
      (by linarith only [hr]) A ρ hρ
  · exact SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla
      f fixed hf data hV' hV'W' hW' hr (MainScales.constants_reference_le_data hr hscale)
      (by linarith only [hr]) A σ hσ
  · exact hfixed

end ExtendibilityPaper.SelectedSubsourceAgreement

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SelectedSubsourceAgreement.channel_eq_of_same_fixed_readout
  unless (← getEnv).contains decl do
    throwError "Unknown audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
