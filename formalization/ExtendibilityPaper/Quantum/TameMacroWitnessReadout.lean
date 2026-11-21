import ExtendibilityPaper.Quantum.TameMacroRecovery
import ExtendibilityPaper.Quantum.TameStateFamilyWidth
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-!
# Producing a macro output witness from the original visible state

The physical channel first changes the original occurrence coordinates to
the visible coordinates of the width-eight completion, takes the actual
deep-cut marginal, and applies the supplied macro channel. Its consistency
property needs only the strict two-radius witness in the information-convex
definition. Width independence allows every admissible working width, and
the same channel works with every correlated finite spectator.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroWitnessReadout

open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints
open TameMacroRecovery FiniteSystem

universe u v w uA

private theorem workingWidth_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ 8*r := by linarith

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem deep_subset_visible (p : Point b R) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) (-2*r) ⊆ WorkingCollar.visibleRegion b (8*r) := by
  rw [← cut_zero p (by linarith : 0 ≤ 8*r)]
  exact cut_mono p (8*r) (by linarith)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem deep_subset_witness (p : Point b R) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) (-2*r) ⊆ WorkingCollar.witnessRegion b (8*r) (2*r) :=
  (deep_subset_visible p hr).trans
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith))

variable (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R)

/-- The literal inward two-radius cut marginal of the original occurrence
state, with its exact finite-factor coordinate change. -/
def deepReadout : QChannel (OriginalBasis (H:=H) p)
    ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) (-2*r))) :=
  ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
    (deep_subset_visible p hr)).comp (fromOriginal (8*r) (workingWidth_nonneg hr) hwidth p)

theorem deepReadout_witnessReadout
    (σ : QState (WitnessBasis (H:=H) (8*r) (workingWidth_nonneg hr) hwidth p r)) :
    (deepReadout p hr hwidth).mapState
      ((witnessReadout (8*r) (workingWidth_nonneg hr) hwidth hr p).mapState σ) =
    ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
      (deep_subset_witness p hr)).mapState σ := by
  rw [deepReadout,QChannel.mapState_comp,witnessReadout,QChannel.mapState_comp,
    fromOriginal_toOriginal]
  exact (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction_trans
    (deep_subset_visible p hr)
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith)) σ

theorem deepReadout_witnessReadout_ancilla
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × WitnessBasis (H:=H) (8*r) (workingWidth_nonneg hr) hwidth p r)) :
    ((deepReadout p hr hwidth).ancilla A).mapState
      (((witnessReadout (8*r) (workingWidth_nonneg hr) hwidth hr p).ancilla A).mapState σ) =
    (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
      (deep_subset_witness p hr)).ancilla A).mapState σ := by
  rw [deepReadout,QChannel.mapState_ancilla_comp,witnessReadout,
    QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction_trans_ancilla
    (deep_subset_visible p hr)
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith)) A σ

/-- Read a protected cut directly from the original visible-state coordinates. -/
def coreReadout {t : ℝ} (ht : t ≤ -3*r) : QChannel (OriginalBasis (H:=H) p)
    ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) t)) :=
  ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
    ((cut_mono p (8*r) (by linarith : t ≤ -2*r)).trans
      (deep_subset_visible p hr))).comp (fromOriginal (8*r) (workingWidth_nonneg hr) hwidth p)

/-- Taking the protected cut after the deep readout is exactly its direct
original-coordinate readout, including all spectator correlations. -/
theorem coreReadout_deepReadout_ancilla {t : ℝ} (ht : t ≤ -3*r)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
      (cut_mono p (8*r) (by linarith : t ≤ -2*r))).ancilla A).mapState
        (((deepReadout p hr hwidth).ancilla A).mapState ρ) =
      ((coreReadout p hr hwidth ht).ancilla A).mapState ρ := by
  rw [deepReadout,coreReadout,QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
  exact (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction_trans_ancilla
    (cut_mono p (8*r) (by linarith : t ≤ -2*r)) (deep_subset_visible p hr) A
    (((fromOriginal (8*r) (workingWidth_nonneg hr) hwidth p).ancilla A).mapState ρ)

variable (Φ : QChannel
  ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) (-2*r)))
  ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) (3*r))))

/-- One physical channel from the original state to the enlarged cut.
Neither the witness nor the spectator enters its definition. -/
def channel : QChannel (OriginalBasis (H:=H) p)
    ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) (3*r))) :=
  Φ.comp (deepReadout p hr hwidth)

/-- The same original-coordinate channel retains every protected joint cut
whenever its macro channel has the all-state protected-cut identity. -/
theorem channel_preserves_cut {t : ℝ} (ht : t ≤ -3*r)
    (hΦcore : ∀ (A : Type uA) [Fintype A] [DecidableEq A]
      (σ : QState (A × (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis
        (cut p (8*r) (-2*r)))),
      (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
        (cut_mono p (8*r) (by linarith : t ≤ 3*r))).ancilla A).mapState
          ((Φ.ancilla A).mapState σ) =
        (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
          (cut_mono p (8*r) (by linarith : t ≤ -2*r))).ancilla A).mapState σ)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
      (cut_mono p (8*r) (by linarith : t ≤ 3*r))).ancilla A).mapState
        (((channel p hr hwidth Φ).ancilla A).mapState ρ) =
      ((coreReadout p hr hwidth ht).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp,hΦcore A]
  exact coreReadout_deepReadout_ancilla p hr hwidth ht A ρ

variable (data : BallDataOn H U R) (hrR : r ≤ R)
variable (hΦ : ∀ σ : (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionState
    (WorkingCollar.witnessRegion b (8*r) (2*r)),
  IsConsistentOn (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
    (WorkingCollar.witnessRegion b (8*r) (2*r)) r hrR σ →
  IsConsistentOn (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
    (cut p (8*r) (3*r)) r hrR
    (Φ.mapState (((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).restriction
      (deep_subset_witness p hr)).mapState σ)))

include hΦ in
/-- Membership supplies the actual strict two-radius witness; the exact
deep readout identity applies the given macro consistency theorem to it. -/
theorem channel_consistent (ρ : QState (OriginalBasis (H:=H) p))
    (hρ : ρ ∈ stateSet data (8*r) (workingWidth_nonneg hr) hwidth hr hrR (by linarith) p) :
    IsConsistentOn (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
      (cut p (8*r) (3*r)) r hrR ((channel p hr hwidth Φ).mapState ρ) := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_stateSet_iff data (8*r) (workingWidth_nonneg hr) hwidth
    hr hrR (by linarith) p ρ).mp hρ
  rw [channel,QChannel.mapState_comp,deepReadout_witnessReadout]
  exact hΦ σ hσ

include hΦ in
/-- The input information convex may use any working width above `2*r`,
including the usual width `4*r`; it is the same set on original factors. -/
theorem channel_consistent_of_width (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (ρ : QState (OriginalBasis (H:=H) p))
    (hρ : ρ ∈ stateSet data a ha haR hr hrR hwa p) :
    IsConsistentOn (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
      (cut p (8*r) (3*r)) r hrR ((channel p hr hwidth Φ).mapState ρ) := by
  apply channel_consistent p hr hwidth Φ data hrR hΦ ρ
  rw [← stateSet_width_eq ha haR (show 0 ≤ 8*r by linarith) hwidth data
    hr hrR hwa (by linarith) p]
  exact hρ

include hΦ in
/-- Tensoring the same physical channel produces an actual positive joint
output witness for every finite spectator and every admissible input width. -/
theorem channel_consistent_ancilla (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p))
    (hρ : ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p) :
    ((channel p hr hwidth Φ).ancilla A).mapState ρ ∈
      (constraints (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
        (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A := by
  change IsConsistentOn _ data _ r hrR
    ((QChannel.traceLeft A _).mapState (((channel p hr hwidth Φ).ancilla A).mapState ρ))
  have heq : (QChannel.traceLeft A _).mapState
      (((channel p hr hwidth Φ).ancilla A).mapState ρ) =
      (channel p hr hwidth Φ).mapState
        ((QChannel.traceLeft A (OriginalBasis p)).mapState ρ) :=
    QState.ext (ancilla_traceLeft (channel p hr hwidth Φ) ρ.val)
  rw [heq]
  exact channel_consistent_of_width p hr hwidth Φ data hrR hΦ a ha haR hwa _
    (physical_marginal_mem data a ha haR A hr hrR hwa p ρ hρ)

/-- The external density is retained exactly, without a consistency premise. -/
theorem channel_preserves_spectator (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    Matrix.partialTraceRight (((channel p hr hwidth Φ).ancilla A).mapState ρ).val =
      Matrix.partialTraceRight ρ.val :=
  ancilla_traceRight (channel p hr hwidth Φ) ρ.val

include hΦ in
/-- A single channel supplies the enlarged positive witness uniformly in
the input completion coordinates and all finite correlated spectators. -/
theorem exists_uniform_channel :
    ∃ Ψ : QChannel (OriginalBasis (H:=H) p)
      ((workingSource H p (8*r) (workingWidth_nonneg hr) hwidth).RegionBasis (cut p (8*r) (3*r))),
      (∀ (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (OriginalBasis (H:=H) p)),
        ρ ∈ stateSet data a ha haR hr hrR hwa p →
          IsConsistentOn (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
            (cut p (8*r) (3*r)) r hrR (Ψ.mapState ρ)) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (A × OriginalBasis (H:=H) p)),
        ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints (workingSource H p (8*r) (workingWidth_nonneg hr) hwidth) data
              (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A := by
  refine ⟨channel p hr hwidth Φ,?_,?_⟩
  · exact channel_consistent_of_width p hr hwidth Φ data hrR hΦ
  · intro A _ _ a ha haR hwa ρ hρ
    exact channel_consistent_ancilla p hr hwidth Φ data hrR hΦ a ha haR hwa A ρ hρ

end ExtendibilityPaper.TameMacroWitnessReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroWitnessReadout.deepReadout_witnessReadout,
      ``ExtendibilityPaper.TameMacroWitnessReadout.deepReadout_witnessReadout_ancilla,
      ``ExtendibilityPaper.TameMacroWitnessReadout.coreReadout,
      ``ExtendibilityPaper.TameMacroWitnessReadout.coreReadout_deepReadout_ancilla,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel_preserves_cut,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent_of_width,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent_ancilla,
      ``ExtendibilityPaper.TameMacroWitnessReadout.channel_preserves_spectator,
      ``ExtendibilityPaper.TameMacroWitnessReadout.exists_uniform_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
