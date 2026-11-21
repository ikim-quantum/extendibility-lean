import ExtendibilityPaper.Geometry.TameGrowthReconstructionCompletion
import ExtendibilityPaper.Quantum.TameMacroRecovery
import ExtendibilityPaper.Quantum.TameStateFamilyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-!
# Actual information-convex states are recovered from their deep interior

The tightly admitted geometric reconstruction grows the inward five-radius
cut to the original visible region. Every complete reference-ball branch is
inside the prescribed strict two-radius witness. Thus the original local
extendibility premise gives one physical recovery channel for every admitted
state and every correlated spectator, with no larger consistent witness.

This is the buffered collar-reconstruction step of manuscript
`prop:collar-recovery`, used in the summary's T1 and T17.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameCollarReconstruction

open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints
open Geometry.MicroRecipe TameMacroRecovery

universe u v w

private theorem gate_ext {X : Type*} {g h : Geometry.Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input)
    (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem deep_subset_visible (p : Point b R) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) (-5*r) ⊆ WorkingCollar.visibleRegion b (8*r) := by
  rw [← cut_zero p (by linarith : 0 ≤ 8*r)]
  exact cut_mono p (8*r) (by linarith)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem deep_subset_witness (p : Point b R) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) (-5*r) ⊆ WorkingCollar.witnessRegion b (8*r) (2*r) :=
  (deep_subset_visible p hr).trans
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith))

/-- The actual reconstruction circuit is admitted in the very witness
region appearing in the information-convex definition. -/
theorem exists_admitted_circuit (p : Point b R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ C : Geometry.Circuit (WorkingCollar.Completion b (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cut p (8*r) (-5*r)) (WorkingCollar.visibleRegion b (8*r)) ∧
      HasAdmittedRecipeProvenance s (U := U) (R := R)
        (WorkingCollar.witnessRegion b (8*r) (2*r)) r
        (standardScheduledConfigurations d micro r) C := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨C,hlen,hrun,hg⟩ := hc.exists_admitted_reconstruction_completion_circuit_eight
    hu.some hr hscale hmicro hmicroMax
  refine ⟨C,hlen,hrun,?_⟩
  intro L hL j
  obtain ⟨cfg,hcfg,c,_,hsupp,branch,hopen,hright,hs,hi,ho,hwitness⟩ :=
    (hg L hL j).exists_exact_branch
  let p : Point f.boundary R := ⟨f,rfl,n,hR,hc,hu⟩
  let s := workingSource H p (8*r) (by linarith) (by linarith)
  let branch' : BallSection s c r := ⟨branch,hopen,hright⟩
  let q : AdmittedRecipe s (U := U) (R := R)
      (WorkingCollar.witnessRegion f.boundary (8*r) (2*r)) r
      (standardScheduledConfigurations d micro r) := {
    query := ⟨c,branch',hwitness,branch_data_admitted (8*r) (by linarith)
      (by linarith) hr p hbuffer branch'⟩
    configuration := cfg
    allowed := hcfg
    enclosed := hsupp }
  refine ⟨q,?_⟩
  apply gate_ext
  · exact hs.symm
  · exact hi.symm
  · exact ho.symm

/-- One physical channel reconstructs the full visible marginal of every
prescribed outer witness, including all correlations with any spectator. -/
theorem exists_recovery (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) (-5*r)))
        (VisibleBasis (H := H) (8*r) (by linarith) (by linarith) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes (witnessSetWithAncilla data (8*r) (by linarith) (by linarith)
          A r (by linarith) p)
          ((s.restriction (deep_subset_witness p hr)).ancilla A)
          ((visibleReadout (8*r) (by linarith) (by linarith) hr p).ancilla A)
          (Φ.ancilla A) := by
  dsimp only
  obtain ⟨C,_,hC,hp⟩ := exists_admitted_circuit (H := H) p hr hscale
    hmicro hmicroMax hbuffer
  exact exists_channel_of_admittedCircuit _ data hC hp (deep_subset_witness p hr)
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith))
    (by linarith) hdata

/-- The same reconstruction written in the original manuscript occurrence
coordinates, using the actual witness partial trace. -/
theorem exists_original_recovery (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) (-5*r))) (OriginalBasis (H := H) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes (witnessSetWithAncilla data (8*r) (by linarith) (by linarith)
          A r (by linarith) p)
          ((s.restriction (deep_subset_witness p hr)).ancilla A)
          ((witnessReadout (8*r) (by linarith) (by linarith) hr p).ancilla A)
          (Φ.ancilla A) := by
  dsimp only
  obtain ⟨Φ,hΦ⟩ := exists_recovery p data hr hscale hmicro hmicroMax hbuffer hdata
  refine ⟨(toOriginal (8*r) (by linarith) (by linarith) p).comp Φ, ?_⟩
  intro A _ _ σ hσ
  rw [QChannel.mapState_ancilla_comp, hΦ A σ hσ]
  exact (QChannel.mapState_ancilla_comp _ _ σ).symm

/-- The literal deep-interior marginal of the original occurrence state. -/
def deepReadout (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    QChannel (OriginalBasis (H := H) p)
      ((workingSource H p (8*r) (by linarith) hwidth).RegionBasis (cut p (8*r) (-5*r))) :=
  ((workingSource H p (8*r) (by linarith) hwidth).restriction
    (deep_subset_visible p hr)).comp (fromOriginal (8*r) (by linarith) hwidth p)

/-- The original-coordinate deep marginal agrees with direct restriction
of the same full positive witness, retaining every spectator correlation. -/
theorem deepReadout_witnessReadout_ancilla (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × WitnessBasis (H := H) (8*r) (by linarith) hwidth p r)) :
    ((deepReadout p hr hwidth).ancilla A).mapState
      (((witnessReadout (8*r) (by linarith) hwidth hr p).ancilla A).mapState σ) =
    (((workingSource H p (8*r) (by linarith) hwidth).restriction
      (deep_subset_witness p hr)).ancilla A).mapState σ := by
  rw [deepReadout, QChannel.mapState_ancilla_comp, witnessReadout,
    QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]
  let s := workingSource H p (8*r) (by linarith) hwidth
  exact s.restriction_trans_ancilla (deep_subset_visible p hr)
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith)) A σ

/-- Every actual admitted IC state, with any finite spectator, is recovered
from its own deep marginal by one fixed physical channel. No witness is
assumed to exist until it is supplied by membership in that IC. -/
theorem exists_recovery_on_stateSet (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) (-5*r))) (OriginalBasis (H := H) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
      ∀ ρ ∈ stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A hr (by linarith) (by linarith) p,
        (Φ.ancilla A).mapState
          (((deepReadout p hr (by linarith)).ancilla A).mapState ρ) = ρ := by
  dsimp only
  obtain ⟨Φ,hΦ⟩ := exists_original_recovery p data hr hscale hmicro hmicroMax hbuffer hdata
  refine ⟨Φ, ?_⟩
  intro A _ _ ρ hρ
  obtain ⟨σ,hσ,rfl⟩ := (mem_stateSetWithAncilla_iff data (8*r) (by linarith)
    (by linarith) A hr (by linarith) (by linarith) p ρ).mp hρ
  rw [deepReadout_witnessReadout_ancilla]
  exact hΦ A σ hσ

/-- Equality of deep joint marginals determines the full admitted joint
state. The scale and data hypotheses are the original geometric ones. -/
theorem deepReadout_injOn_stateSetWithAncilla (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn (((deepReadout (H := H) p hr (by linarith)).ancilla A).mapState)
      (stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A hr (by linarith) (by linarith) p) := by
  obtain ⟨Φ,hΦ⟩ := exists_recovery_on_stateSet p data hr hscale hmicro hmicroMax hbuffer hdata
  intro ρ hρ τ hτ heq
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState heq).trans (hΦ A τ hτ))

end ExtendibilityPaper.TameCollarReconstruction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameCollarReconstruction.exists_admitted_circuit,
      ``ExtendibilityPaper.TameCollarReconstruction.exists_recovery,
      ``ExtendibilityPaper.TameCollarReconstruction.exists_original_recovery,
      ``ExtendibilityPaper.TameCollarReconstruction.deepReadout_witnessReadout_ancilla,
      ``ExtendibilityPaper.TameCollarReconstruction.exists_recovery_on_stateSet,
      ``ExtendibilityPaper.TameCollarReconstruction.deepReadout_injOn_stateSetWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
