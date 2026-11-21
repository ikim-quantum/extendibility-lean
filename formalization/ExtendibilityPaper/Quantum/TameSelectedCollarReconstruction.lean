import ExtendibilityPaper.Geometry.TameGrowthSelectedReconstruction
import ExtendibilityPaper.Quantum.TameSelectedMacroRecovery
import ExtendibilityPaper.Quantum.TameSelectedStateFamilyWidth
import ExtendibilityPaper.Quantum.TameTrivialAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-!
# Selected information-convex states are recovered from their deep region

The tightly admitted geometric reconstruction grows the inward five-radius
cut on the moving components to the original visible region. The fixed
components remain in the input. Every complete reference-ball branch lies
inside the selected strict two-radius witness. Original local extendibility
therefore gives one recovery channel for all selected positive witnesses and
all correlated spectators, without assuming a full exterior witness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedCollarReconstruction

open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints
open Geometry.MicroRecipe TameSelectedMacroRecovery
open TameSelectedStateFamily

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
theorem deep_subset_visible (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) K (-5*r) ⊆ WorkingCollar.visibleRegion b (8*r) := by
  rw [← cut_zero p (by linarith : 0 ≤ 8*r) K]
  exact cut_mono p (8*r) K (by linarith)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem deep_subset_witness (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) K (-5*r) ⊆ WorkingCollar.selectedWitnessRegion b (8*r) K (2*r) :=
  (deep_subset_visible p K hr).trans
    (WorkingCollar.visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))

/-- The actual reconstruction circuit is admitted in the very witness
region appearing in the information-convex definition. -/
theorem exists_admitted_circuit (p : Point b R) (K : Set N) {r micro : ℝ}
    (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hbuffer : p.HasDataBuffer U (8*r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ C : Geometry.Circuit (WorkingCollar.Completion b (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cut p (8*r) K (-5*r)) (WorkingCollar.visibleRegion b (8*r)) ∧
      HasAdmittedRecipeProvenance s (U := U) (R := R)
        (WorkingCollar.selectedWitnessRegion b (8*r) K (2*r)) r
        (standardScheduledConfigurations d micro r) C := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨C,hlen,hrun,hg⟩ := hc.exists_selected_admitted_reconstruction_completion_circuit_eight
    hu.some hr hscale hmicro hmicroMax K hK
  refine ⟨C,hlen,hrun,?_⟩
  intro L hL j
  obtain ⟨cfg,hcfg,c,_,hsupp,branch,hopen,hright,hs,hi,ho,hwitness⟩ :=
    (hg L hL j).exists_exact_branch
  let p : Point f.boundary R := ⟨f,rfl,n,hR,hc,hu⟩
  let s := workingSource H p (8*r) (by linarith) (by linarith)
  let branch' : BallSection s c r := ⟨branch,hopen,hright⟩
  let q : AdmittedRecipe s (U := U) (R := R)
      (WorkingCollar.selectedWitnessRegion f.boundary (8*r) K (2*r)) r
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
theorem exists_recovery (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) K (-5*r)))
        (VisibleBasis (H := H) (8*r) (by linarith) (by linarith) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes (witnessSetWithAncilla data (8*r) (by linarith) (by linarith)
          A K r (by linarith) p)
          ((s.restriction (deep_subset_witness p K hr)).ancilla A)
          ((visibleReadout (8*r) (by linarith) (by linarith) K r p).ancilla A)
          (Φ.ancilla A) := by
  dsimp only
  obtain ⟨C,_,hC,hp⟩ := exists_admitted_circuit (H := H) p K hr hscale
    hmicro hmicroMax hK hbuffer
  exact exists_channel_of_admittedCircuit _ data hC hp (deep_subset_witness p K hr)
    (WorkingCollar.visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))
    (by linarith) hdata

/-- The same reconstruction written in the original manuscript occurrence
coordinates, using the actual witness partial trace. -/
theorem exists_original_recovery (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) K (-5*r))) (OriginalBasis (H := H) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes (witnessSetWithAncilla data (8*r) (by linarith) (by linarith)
          A K r (by linarith) p)
          ((s.restriction (deep_subset_witness p K hr)).ancilla A)
          ((witnessReadout (8*r) (by linarith) (by linarith) K r p).ancilla A)
          (Φ.ancilla A) := by
  dsimp only
  obtain ⟨Φ,hΦ⟩ := exists_recovery p K data hr hscale hmicro hmicroMax hK hbuffer hdata
  refine ⟨(toOriginal (8*r) (by linarith) (by linarith) p).comp Φ, ?_⟩
  intro A _ _ σ hσ
  rw [QChannel.mapState_ancilla_comp, hΦ A σ hσ]
  exact (QChannel.mapState_ancilla_comp _ _ σ).symm

/-- The literal deep-interior marginal of the original occurrence state. -/
def deepReadout (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    QChannel (OriginalBasis (H := H) p)
      ((workingSource H p (8*r) (by linarith) hwidth).RegionBasis (cut p (8*r) K (-5*r))) :=
  ((workingSource H p (8*r) (by linarith) hwidth).restriction
    (deep_subset_visible p K hr)).comp (fromOriginal (8*r) (by linarith) hwidth p)

/-- The original-coordinate deep marginal agrees with direct restriction
of the same selected positive witness, retaining every spectator correlation. -/
theorem deepReadout_witnessReadout_ancilla (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × WitnessBasis (H := H) (8*r) (by linarith) hwidth p K r)) :
    ((deepReadout p K hr hwidth).ancilla A).mapState
      (((witnessReadout (8*r) (by linarith) hwidth K r p).ancilla A).mapState σ) =
    (((workingSource H p (8*r) (by linarith) hwidth).restriction
      (deep_subset_witness p K hr)).ancilla A).mapState σ := by
  rw [deepReadout, QChannel.mapState_ancilla_comp, TameSelectedStateFamily.witnessReadout,
    QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]
  let s := workingSource H p (8*r) (by linarith) hwidth
  exact s.restriction_trans_ancilla (deep_subset_visible p K hr)
    (WorkingCollar.visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r)) A σ

/-- Every actual selected IC state, with any finite spectator, is recovered
from its own deep marginal by one fixed physical channel. No witness is
assumed to exist until it is supplied by membership in that IC. -/
theorem exists_recovery_on_stateSet (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) K (-5*r))) (OriginalBasis (H := H) p),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
      ∀ ρ ∈ stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A K hr (by linarith) (by linarith) p,
        (Φ.ancilla A).mapState
          (((deepReadout p K hr (by linarith)).ancilla A).mapState ρ) = ρ := by
  dsimp only
  obtain ⟨Φ,hΦ⟩ := exists_original_recovery p K data hr hscale hmicro hmicroMax hK hbuffer hdata
  refine ⟨Φ, ?_⟩
  intro A _ _ ρ hρ
  obtain ⟨σ,hσ,rfl⟩ := (mem_stateSetWithAncilla_iff data (8*r) (by linarith)
    (by linarith) A K hr (by linarith) (by linarith) p ρ).mp hρ
  rw [deepReadout_witnessReadout_ancilla]
  exact hΦ A σ hσ

/-- Equality of deep joint marginals determines the full admitted joint
state. The scale and data hypotheses are the original geometric ones. -/
theorem deepReadout_injOn_stateSetWithAncilla (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn (((deepReadout (H := H) p K hr (by linarith)).ancilla A).mapState)
      (stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A K hr (by linarith) (by linarith) p) := by
  obtain ⟨Φ,hΦ⟩ := exists_recovery_on_stateSet p K data hr hscale hmicro hmicroMax hK hbuffer hdata
  intro ρ hρ τ hτ heq
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState heq).trans (hΦ A τ hτ))

/-- Inserting a one-dimensional spectator retains the same selected witness. -/
theorem addTrivialAncilla_mem (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : 2*r < a) (ρ : QState (OriginalBasis (H := H) p))
    (hρ : ρ ∈ TameSelectedStateFamily.stateSet data a ha haR K hr hrR hw p) :
    (QChannel.addTrivialAncilla _).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla data a ha haR PUnit K hr hrR hw p := by
  obtain ⟨σ,hσ,he⟩ := (TameSelectedStateFamily.mem_stateSet_iff
    data a ha haR K hr hrR hw p ρ).mp hρ
  apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff
    data a ha haR PUnit K hr hrR hw p _).mpr
  refine ⟨(QChannel.addTrivialAncilla _).mapState σ,?_,?_⟩
  · change (QChannel.traceLeft PUnit _).mapState
      ((QChannel.addTrivialAncilla _).mapState σ) ∈
        TameSelectedStateFamily.witnessSet data a ha haR K r hrR p
    simpa only [QChannel.traceLeft_addTrivialAncilla_state] using hσ
  · rw [QChannel.ancilla_addTrivialAncilla_state,he]

set_option maxHeartbeats 1000000 in
/-- The selected deep readout also determines each ordinary admitted state. -/
theorem deepReadout_injOn_stateSet (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    InjOn (deepReadout (H := H) p K hr (by linarith)).mapState
      (TameSelectedStateFamily.stateSet data (8*r) (by linarith) (by linarith)
        K hr (by linarith) (by linarith) p) := by
  intro ρ hρ τ hτ he
  have hinj := deepReadout_injOn_stateSetWithAncilla p K data hr hscale hmicro hmicroMax hK
    hbuffer hdata PUnit.{1}
  have hlift : (QChannel.addTrivialAncilla (OriginalBasis (H := H) p) :
      QChannel _ (PUnit.{1} × _)).mapState ρ = (QChannel.addTrivialAncilla _).mapState τ := by
    apply hinj
      (addTrivialAncilla_mem p K data (8*r) (by linarith) (by linarith)
        hr (by linarith) (by linarith) ρ hρ)
      (addTrivialAncilla_mem p K data (8*r) (by linarith) (by linarith)
        hr (by linarith) (by linarith) τ hτ)
    exact (QChannel.ancilla_addTrivialAncilla_state _ ρ).trans
      ((congrArg (QChannel.addTrivialAncilla _).mapState he).trans
        (QChannel.ancilla_addTrivialAncilla_state _ τ).symm)
  exact QChannel.addTrivialAncilla_mapState_injective hlift

/-- Completion width is only bookkeeping: the same deep readout is injective
on the selected family defined using any admissible completion width. -/
theorem deepReadout_injOn_stateSetWithAncilla_any_width
    (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn (((deepReadout (H := H) p K hr (by linarith)).ancilla A).mapState)
      (TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr (by linarith) hwa p) := by
  rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq ha haR
    (by linarith : 0 ≤ 8*r) (by linarith : 8*r < R) data A K hr (by linarith)
    hwa (by linarith) p]
  exact deepReadout_injOn_stateSetWithAncilla p K data hr hscale hmicro hmicroMax hK
    hbuffer hdata A

theorem deepReadout_injOn_stateSet_any_width
    (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a) :
    InjOn (deepReadout (H := H) p K hr (by linarith)).mapState
      (TameSelectedStateFamily.stateSet data a ha haR K hr (by linarith) hwa p) := by
  rw [TameSelectedStateFamily.stateSet_width_eq ha haR
    (by linarith : 0 ≤ 8*r) (by linarith : 8*r < R) data K hr (by linarith)
    hwa (by linarith) p]
  exact deepReadout_injOn_stateSet p K data hr hscale hmicro hmicroMax hK hbuffer hdata

end ExtendibilityPaper.TameSelectedCollarReconstruction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_admitted_circuit,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_recovery,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_original_recovery,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_witnessReadout_ancilla,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_recovery_on_stateSet,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.addTrivialAncilla_mem,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSet,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla_any_width,
      ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSet_any_width] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
