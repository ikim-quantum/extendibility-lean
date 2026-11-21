import ExtendibilityPaper.MainScales
import ExtendibilityPaper.Quantum.TameSelectedCollarReconstruction
import ExtendibilityPaper.Quantum.TameSelectedMacroWitness

/-!
# The selected macro witness extends its original input

The output contains the selected strict witness, so its original readout
is a selected information-convex state. The selected deep readout, retaining
all fixed components, determines that state. Consequently a retained macro
channel preserving this readout is an actual positive extension, including
every spectator correlation, without any full outer witness assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedMacroExtension
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open TameSelectedMacroRecovery ImmersedConstraints TameSelectedStateFamily

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

private theorem nonneg_eight {r : ℝ} (hr : 0 < r) : 0 ≤ 8*r := by linarith

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem visible_subset_output (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) :
    WorkingCollar.visibleRegion b (8*r) ⊆ cut p (8*r) K (3*r) :=
  visible_subset_cut p (by positivity) K (by positivity)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem witness_subset_output (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R) :
    WorkingCollar.selectedWitnessRegion b (8*r) K (2*r) ⊆ cut p (8*r) K (3*r) :=
  selectedWitness_subset_cut p (by positivity) hw K (by positivity) (by linarith)

/-- The unchanged original occurrence readout from the selected macro host. -/
def originalReadout (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) (hw : 8*r < R) :
    QChannel ((workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis (cut p (8*r) K (3*r)))
      (OriginalBasis (H := H) p) :=
  (toOriginal (8*r) (nonneg_eight hr) hw p).comp
    ((workingSource H p (8*r) (nonneg_eight hr) hw).restriction (visible_subset_output p K hr))

theorem originalReadout_mem (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis
      (cut p (8*r) K (3*r))))
    (hσ : σ ∈ (constraints (workingSource H p (8*r) (nonneg_eight hr) hw) data
      (cut p (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A) :
    ((originalReadout p K hr hw).ancilla A).mapState σ ∈
      stateSetWithAncilla data (8*r) (nonneg_eight hr) hw A K hr hrR (by linarith) p := by
  let s := workingSource H p (8*r) (nonneg_eight hr) hw
  let τ := ((s.restriction (witness_subset_output p K hr hw)).ancilla A).mapState σ
  have hτ : τ ∈ witnessSetWithAncilla data (8*r) (nonneg_eight hr) hw A K r hrR p := by
    change IsConsistentOn s data (WorkingCollar.selectedWitnessRegion b (8*r) K (2*r)) r hrR
      ((QChannel.traceLeft A _).mapState τ)
    have heq : (QChannel.traceLeft A _).mapState τ =
        (s.restriction (witness_subset_output p K hr hw)).mapState
          ((QChannel.traceLeft A _).mapState σ) :=
      QState.ext (FiniteSystem.ancilla_traceLeft (s.restriction (witness_subset_output p K hr hw)) σ.val)
    rw [heq]
    exact IsConsistentOn.restrict s data hσ (witness_subset_output p K hr hw)
  apply (mem_stateSetWithAncilla_iff data (8*r) (nonneg_eight hr) hw A K hr hrR
    (by linarith) p _).mpr
  refine ⟨τ,hτ,?_⟩
  rw [TameSelectedStateFamily.witnessReadout,originalReadout,
    QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
  apply congrArg ((toOriginal (8*r) (nonneg_eight hr) hw p).ancilla A).mapState
  exact s.restriction_trans_ancilla
    (WorkingCollar.visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))
    (witness_subset_output p K hr hw) A σ

theorem deepReadout_originalReadout (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis
      (cut p (8*r) K (3*r)))) :
    ((TameSelectedCollarReconstruction.deepReadout p K hr hw).ancilla A).mapState
      (((originalReadout p K hr hw).ancilla A).mapState σ) =
      (((workingSource H p (8*r) (nonneg_eight hr) hw).restriction
        (cut_mono p (8*r) K (by linarith : -5*r ≤ 3*r))).ancilla A).mapState σ := by
  rw [TameSelectedCollarReconstruction.deepReadout,originalReadout,
    QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact (workingSource H p (8*r) (nonneg_eight hr) hw).restriction_trans_ancilla
    (TameSelectedCollarReconstruction.deep_subset_visible p K hr) (visible_subset_output p K hr) A σ

/-- A retained channel's consistency and selected deep-core identity imply
the full original extension law for that same physical channel. -/
theorem originalReadout_eq (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H := H) p)
      ((workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis (cut p (8*r) K (3*r))))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ stateSetWithAncilla data (8*r) (nonneg_eight hr) hw A K hr hrR (by linarith) p)
    (hΨ : (Ψ.ancilla A).mapState ρ ∈
      (constraints (workingSource H p (8*r) (nonneg_eight hr) hw) data
        (cut p (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A)
    (hcore : (((workingSource H p (8*r) (nonneg_eight hr) hw).restriction
      (cut_mono p (8*r) K (by linarith : -5*r ≤ 3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ) =
      ((TameSelectedCollarReconstruction.deepReadout p K hr hw).ancilla A).mapState ρ) :
    ((originalReadout p K hr hw).ancilla A).mapState ((Ψ.ancilla A).mapState ρ) = ρ := by
  apply TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla p K data hr
    (MainScales.reconstruction_bound hr hscale) hmicro (MainScales.microscopic_bound hsmall)
    hK hbuffer hdata A (originalReadout_mem p K data hr hw hrR A _ hΨ) hρ
  rw [deepReadout_originalReadout]
  exact hcore

/-- The actual selected macro channel provides a positive extension of every
selected original state, with the same channel for all spectators. -/
theorem exists_extension_channel (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r)
    (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    let s := workingSource H p (8*r) (nonneg_eight hr) hw
    ∃ Ψ : QChannel (OriginalBasis (H := H) p) (s.RegionBasis (cut p (8*r) K (3*r))),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (ρ : QState (A × OriginalBasis (H := H) p)),
        ρ ∈ stateSetWithAncilla data (8*r) (nonneg_eight hr) hw A K hr hrR (by linarith) p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints s data (cut p (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A ∧
          ((originalReadout p K hr hw).ancilla A).mapState ((Ψ.ancilla A).mapState ρ) = ρ := by
  intro hw hrR s
  obtain ⟨Ψ, _, hΨ, hcore⟩ := TameSelectedMacroWitness.exists_original_witness_channel_full
    p data hr (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall)
    hbuffer hdata K hK
  refine ⟨Ψ, ?_⟩
  intro A _ _ ρ hρ
  have hσ := hΨ A (8*r) (nonneg_eight hr) hw (by linarith) ρ hρ
  refine ⟨hσ, originalReadout_eq p K data hr hw hrR hmicro hsmall hscale hK
    hbuffer hdata Ψ A ρ hρ hσ ?_⟩
  exact hcore (-5*r) (by linarith) A ρ

end ExtendibilityPaper.TameSelectedMacroExtension

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedMacroExtension.originalReadout_mem,
      ``ExtendibilityPaper.TameSelectedMacroExtension.deepReadout_originalReadout,
      ``ExtendibilityPaper.TameSelectedMacroExtension.originalReadout_eq,
      ``ExtendibilityPaper.TameSelectedMacroExtension.exists_extension_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
