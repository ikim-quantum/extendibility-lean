import ExtendibilityPaper.Quantum.TameSelectedStateFamilyWidth
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla
import ExtendibilityPaper.Quantum.ImmersedWitnessAncilla

/-!
# Original-coordinate channels from selected positive witnesses

An arbitrary visible source region can be read directly from the original
occurrence factors. A channel on that region which constructs a consistent
output from every selected witness therefore gives one original-coordinate
channel, uniformly in working width and correlated finite spectators.
The channel and readout do not depend on a witness or a spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedMacroWitnessReadout

open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily
open ImmersedConstraints FiniteSystem

universe u v w

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (p : Point b R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
variable {D V : Set (WorkingCollar.Completion b a)} (hD : D ⊆ visibleRegion b a)

/-- Literal marginal on any visible source region, in original input coordinates. -/
def deepReadout : QChannel (OriginalBasis (H:=H) p)
    ((workingSource H p a ha haR).RegionBasis D) :=
  ((workingSource H p a ha haR).restriction hD).comp (fromOriginal a ha haR p)

/-- Reading a selected witness through the original factors gives its actual
finite marginal on `D`. No local consistency assumption is required. -/
theorem deepReadout_witnessReadout (K : Set N) (r : ℝ)
    (σ : QState (TameSelectedStateFamily.WitnessBasis (H:=H) a ha haR p K r)) :
    (deepReadout p a ha haR hD).mapState
      ((TameSelectedStateFamily.witnessReadout a ha haR K r p).mapState σ) =
    ((workingSource H p a ha haR).restriction
      (hD.trans (visibleRegion_subset_selectedWitnessRegion b a K (2*r)))).mapState σ := by
  rw [deepReadout, QChannel.mapState_comp, TameSelectedStateFamily.witnessReadout,
    QChannel.mapState_comp, fromOriginal_toOriginal]
  exact (workingSource H p a ha haR).restriction_trans hD
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) σ

/-- The same exact readout identity retains every spectator correlation. -/
theorem deepReadout_witnessReadout_ancilla (K : Set N) (r : ℝ)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × TameSelectedStateFamily.WitnessBasis (H:=H) a ha haR p K r)) :
    ((deepReadout p a ha haR hD).ancilla A).mapState
      (((TameSelectedStateFamily.witnessReadout a ha haR K r p).ancilla A).mapState σ) =
    (((workingSource H p a ha haR).restriction
      (hD.trans (visibleRegion_subset_selectedWitnessRegion b a K (2*r)))).ancilla A).mapState σ := by
  rw [deepReadout, QChannel.mapState_ancilla_comp, TameSelectedStateFamily.witnessReadout,
    QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]
  exact (workingSource H p a ha haR).restriction_trans_ancilla hD
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) A σ

variable (Φ : QChannel ((workingSource H p a ha haR).RegionBasis D)
  ((workingSource H p a ha haR).RegionBasis V))

/-- The original-coordinate output channel; no witness, data, fixed subset,
or ancillary system enters this definition. -/
def channel : QChannel (OriginalBasis (H:=H) p)
    ((workingSource H p a ha haR).RegionBasis V) :=
  Φ.comp (deepReadout p a ha haR hD)

/-- Every literal protected marginal of the supplied channel is retained on
all original input operators. -/
theorem channel_preserves_core_operator {C : Set (WorkingCollar.Completion b a)}
    (hCD : C ⊆ D) (hCV : C ⊆ V)
    (hΦcore : ∀ X : Operator ((workingSource H p a ha haR).RegionBasis D),
      ((workingSource H p a ha haR).restriction hCV).toLinearMap (Φ.toLinearMap X) =
        ((workingSource H p a ha haR).restriction hCD).toLinearMap X)
    (X : Operator (OriginalBasis (H:=H) p)) :
    ((workingSource H p a ha haR).restriction hCV).toLinearMap
      ((channel p a ha haR hD Φ).toLinearMap X) =
    (deepReadout p a ha haR (hCD.trans hD)).toLinearMap X := by
  change ((workingSource H p a ha haR).restriction hCV).toLinearMap
    (Φ.toLinearMap ((deepReadout p a ha haR hD).toLinearMap X)) = _
  rw [hΦcore]
  exact FiniteSystem.restriction_comp
    ((workingSource H p a ha haR).regionSites_mono hD)
    ((workingSource H p a ha haR).regionSites_mono hCD)
    ((fromOriginal a ha haR p).toLinearMap X)

/-- The protected marginal identity holds on arbitrary joint density matrices,
without information-convex membership or any consistency hypothesis. -/
theorem channel_preserves_core_ancilla {C : Set (WorkingCollar.Completion b a)}
    (hCD : C ⊆ D) (hCV : C ⊆ V)
    (hΦcore : ∀ X : Operator ((workingSource H p a ha haR).RegionBasis D),
      ((workingSource H p a ha haR).restriction hCV).toLinearMap (Φ.toLinearMap X) =
        ((workingSource H p a ha haR).restriction hCD).toLinearMap X)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p a ha haR).restriction hCV).ancilla A).mapState
      (((channel p a ha haR hD Φ).ancilla A).mapState ρ) =
    ((deepReadout p a ha haR (hCD.trans hD)).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (channel_preserves_core_operator p a ha haR hD Φ
    hCD hCV hΦcore (Matrix.bipartiteBlock ρ.val i j)) x) y

/-- Trace preservation retains the external density for every input. -/
theorem channel_preserves_spectator (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    Matrix.partialTraceRight (((channel p a ha haR hD Φ).ancilla A).mapState ρ).val =
      Matrix.partialTraceRight ρ.val :=
  ancilla_traceRight (channel p a ha haR hD Φ) ρ.val

variable (data : BallDataOn H U R) (K : Set N) {r : ℝ}
variable (hr : 0 < r) (hrR : r ≤ R) (hwa : 2*r < a)
variable (hΦ : ∀ σ : (workingSource H p a ha haR).RegionState
    (selectedWitnessRegion b a K (2*r)),
  IsConsistentOn (workingSource H p a ha haR) data
    (selectedWitnessRegion b a K (2*r)) r hrR σ →
  IsConsistentOn (workingSource H p a ha haR) data V r hrR
    (Φ.mapState (((workingSource H p a ha haR).restriction
      (hD.trans (visibleRegion_subset_selectedWitnessRegion b a K (2*r)))).mapState σ)))

include hΦ in
/-- An actual selected positive witness supplies the enlarged consistent
output of this one original-coordinate channel. -/
theorem channel_consistent (ρ : QState (OriginalBasis (H:=H) p))
    (hρ : ρ ∈ TameSelectedStateFamily.stateSet data a ha haR K hr hrR hwa p) :
    IsConsistentOn (workingSource H p a ha haR) data V r hrR
      ((channel p a ha haR hD Φ).mapState ρ) := by
  obtain ⟨σ,hσ,rfl⟩ := (TameSelectedStateFamily.mem_stateSet_iff
    data a ha haR K hr hrR hwa p ρ).mp hρ
  rw [channel, QChannel.mapState_comp, deepReadout_witnessReadout]
  exact hΦ σ hσ

include hΦ hwa in
/-- Selected information-convex membership can be presented at any admissible
working width, while the actual output channel stays unchanged. -/
theorem channel_consistent_of_width (c : ℝ) (hc : 0 ≤ c) (hcR : c < R) (hwc : 2*r < c)
    (ρ : QState (OriginalBasis (H:=H) p))
    (hρ : ρ ∈ TameSelectedStateFamily.stateSet data c hc hcR K hr hrR hwc p) :
    IsConsistentOn (workingSource H p a ha haR) data V r hrR
      ((channel p a ha haR hD Φ).mapState ρ) := by
  apply channel_consistent p a ha haR hD Φ data K hr hrR hwa hΦ ρ
  rw [TameSelectedStateFamily.stateSet_width_eq ha haR hc hcR data K hr hrR hwa hwc p]
  exact hρ

include hΦ in
/-- Ordinary positive witness construction already gives positive output
witnesses beside every finite correlated spectator. -/
theorem channel_consistent_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p))
    (hρ : ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hwa p) :
    ((channel p a ha haR hD Φ).ancilla A).mapState ρ ∈
      (constraints (workingSource H p a ha haR) data V r hrR).witnessStatesWithAncilla A := by
  obtain ⟨σ,hσ,rfl⟩ := (TameSelectedStateFamily.mem_stateSetWithAncilla_iff
    data a ha haR A K hr hrR hwa p ρ).mp hρ
  rw [channel, QChannel.mapState_ancilla_comp, deepReadout_witnessReadout_ancilla]
  exact witness_output_consistent_ancilla (workingSource H p a ha haR) data hrR
    (hD.trans (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) Φ hΦ A σ hσ

include hΦ hwa in
/-- The same channel works uniformly in input working width and spectator. -/
theorem channel_consistent_ancilla_of_width
    (c : ℝ) (hc : 0 ≤ c) (hcR : c < R) (hwc : 2*r < c)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p))
    (hρ : ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data c hc hcR A K hr hrR hwc p) :
    ((channel p a ha haR hD Φ).ancilla A).mapState ρ ∈
      (constraints (workingSource H p a ha haR) data V r hrR).witnessStatesWithAncilla A := by
  apply channel_consistent_ancilla p a ha haR hD Φ data K hr hrR hwa hΦ A ρ
  rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq
    ha haR hc hcR data A K hr hrR hwa hwc p]
  exact hρ

include hΦ hwa in
/-- This is a single physical channel, chosen before the input width, state,
and finite spectator. Its output itself is the required positive witness. -/
theorem exists_uniform_channel :
    ∃ Ψ : QChannel (OriginalBasis (H:=H) p) ((workingSource H p a ha haR).RegionBasis V),
      (∀ (c : ℝ) (hc : 0 ≤ c) (hcR : c < R) (hwc : 2*r < c)
        (ρ : QState (OriginalBasis (H:=H) p)),
        ρ ∈ TameSelectedStateFamily.stateSet data c hc hcR K hr hrR hwc p →
          IsConsistentOn (workingSource H p a ha haR) data V r hrR (Ψ.mapState ρ)) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (c : ℝ) (hc : 0 ≤ c) (hcR : c < R) (hwc : 2*r < c)
        (ρ : QState (A × OriginalBasis (H:=H) p)),
        ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data c hc hcR A K hr hrR hwc p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints (workingSource H p a ha haR) data V r hrR).witnessStatesWithAncilla A := by
  refine ⟨channel p a ha haR hD Φ, ?_, ?_⟩
  · exact channel_consistent_of_width p a ha haR hD Φ data K hr hrR hwa hΦ
  · intro A _ _ c hc hcR hwc ρ hρ
    exact channel_consistent_ancilla_of_width p a ha haR hD Φ data K hr hrR hwa hΦ
      c hc hcR hwc A ρ hρ

end ExtendibilityPaper.TameSelectedMacroWitnessReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout_witnessReadout,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout_witnessReadout_ancilla,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_core_operator,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_core_ancilla,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_spectator,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_of_width,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_ancilla,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_ancilla_of_width,
      ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.exists_uniform_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
