import ExtendibilityPaper.MainScales
import ExtendibilityPaper.Quantum.TameMacroWitness
import ExtendibilityPaper.Quantum.TameCollarReconstruction

/-! The constructed macro witness is an extension of the original admitted
state. Consistency makes its original readout an actual IC state; equality
of the protected deep marginal then determines the entire original readout.
All identities retain arbitrary correlations with an external spectator. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameMacroExtension
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open TameMacroRecovery ImmersedConstraints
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
theorem visible_subset_output (p : Point b R) {r : ℝ} (hr : 0 < r) :
    WorkingCollar.visibleRegion b (8*r) ⊆ cut p (8*r) (3*r) := by
  rw [← cut_zero p (by linarith : 0 ≤ 8*r)]
  exact cut_mono p (8*r) (by linarith)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem witness_subset_output (p : Point b R) {r : ℝ} (hr : 0 < r) :
    WorkingCollar.witnessRegion b (8*r) (2*r) ⊆ cut p (8*r) (3*r) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  intro z hz
  apply (WorkingCollar.mem_cutRegion_iff hu.some (8*r) (8*r) (by linarith)
    (by linarith : 0 ≤ 3*r) z).mpr
  change -(2*r) < z.val.2 at hz
  linarith

/-- Literal readout of the original source from the macro output. -/
def originalReadout (p : Point b R) {r : ℝ} (hr : 0 < r) (hw : 8*r < R) :
    QChannel ((workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis (cut p (8*r) (3*r)))
      (OriginalBasis (H := H) p) :=
  (toOriginal (8*r) (nonneg_eight hr) hw p).comp
    ((workingSource H p (8*r) (nonneg_eight hr) hw).restriction (visible_subset_output p hr))

theorem originalReadout_mem (p : Point b R) (data : BallDataOn H U R)
    {r : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis (cut p (8*r) (3*r))))
    (hσ : σ ∈ (constraints (workingSource H p (8*r) (nonneg_eight hr) hw) data
      (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A) :
    ((originalReadout p hr hw).ancilla A).mapState σ ∈
      stateSetWithAncilla data (8*r) (nonneg_eight hr) hw A hr hrR (by linarith) p := by
  let s := workingSource H p (8*r) (nonneg_eight hr) hw
  let τ := ((s.restriction (witness_subset_output p hr)).ancilla A).mapState σ
  have hτ : τ ∈ witnessSetWithAncilla data (8*r) (nonneg_eight hr) hw A r hrR p := by
    change IsConsistentOn s data (WorkingCollar.witnessRegion b (8*r) (2*r)) r hrR
      ((QChannel.traceLeft A _).mapState τ)
    have heq : (QChannel.traceLeft A _).mapState τ =
        (s.restriction (witness_subset_output p hr)).mapState
          ((QChannel.traceLeft A _).mapState σ) :=
      QState.ext (FiniteSystem.ancilla_traceLeft (s.restriction (witness_subset_output p hr)) σ.val)
    rw [heq]
    exact IsConsistentOn.restrict s data hσ (witness_subset_output p hr)
  apply (mem_stateSetWithAncilla_iff data (8*r) (nonneg_eight hr) hw A hr hrR (by linarith) p _).mpr
  refine ⟨τ,hτ,?_⟩
  rw [witnessReadout,originalReadout,QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
  apply congrArg ((toOriginal (8*r) (nonneg_eight hr) hw p).ancilla A).mapState
  exact s.restriction_trans_ancilla
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by linarith))
    (witness_subset_output p hr) A σ

theorem deepReadout_originalReadout (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H p (8*r) (nonneg_eight hr) hw).RegionBasis (cut p (8*r) (3*r)))) :
    ((TameCollarReconstruction.deepReadout p hr hw).ancilla A).mapState
      (((originalReadout p hr hw).ancilla A).mapState σ) =
      (((workingSource H p (8*r) (nonneg_eight hr) hw).restriction
        (cut_mono p (8*r) (by linarith : -5*r ≤ 3*r))).ancilla A).mapState σ := by
  rw [TameCollarReconstruction.deepReadout,originalReadout,
    QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact (workingSource H p (8*r) (nonneg_eight hr) hw).restriction_trans_ancilla
    (TameCollarReconstruction.deep_subset_visible p hr) (visible_subset_output p hr) A σ

/-- Actual positive extension: its full original joint marginal is the
input, and every local reference on the enlarged output is satisfied. -/
theorem exists_extension_channel (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    let s := workingSource H p (8*r) (nonneg_eight hr) hw
    ∃ Ψ : QChannel (OriginalBasis (H := H) p) (s.RegionBasis (cut p (8*r) (3*r))),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (ρ : QState (A × OriginalBasis (H := H) p)),
        ρ ∈ stateSetWithAncilla data (8*r) (nonneg_eight hr) hw A hr hrR (by linarith) p →
        (Ψ.ancilla A).mapState ρ ∈
          (constraints s data (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A ∧
        ((originalReadout p hr hw).ancilla A).mapState ((Ψ.ancilla A).mapState ρ) = ρ := by
  intro hw hrR s
  obtain ⟨Ψ,hΨ,hcore⟩ := TameMacroWitness.exists_original_witness_channel_with_core p data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hbuffer hdata
  refine ⟨Ψ,?_⟩
  intro A _ _ ρ hρ
  have hσ := hΨ A (8*r) (nonneg_eight hr) hw (by linarith) ρ hρ
  refine ⟨hσ,?_⟩
  apply TameCollarReconstruction.deepReadout_injOn_stateSetWithAncilla p data hr
    (MainScales.reconstruction_bound hr hscale) hmicro
    (MainScales.microscopic_bound hsmall) hbuffer hdata A
    (originalReadout_mem p data hr hw hrR A _ hσ) hρ
  rw [deepReadout_originalReadout]
  exact hcore (-5*r) (by linarith) A ρ

end ExtendibilityPaper.TameMacroExtension

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameMacroExtension.originalReadout_mem,
      ``ExtendibilityPaper.TameMacroExtension.deepReadout_originalReadout,
      ``ExtendibilityPaper.TameMacroExtension.exists_extension_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
