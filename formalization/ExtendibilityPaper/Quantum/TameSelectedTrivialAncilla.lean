import ExtendibilityPaper.Quantum.TameTrivialAncilla
import ExtendibilityPaper.Quantum.TameSelectedStateFamily

/-! Trivial spectator insertion preserves the selected positive witness exactly. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper

namespace TameSelectedStateFamily
open Geometry Geometry.TameParameterSpace TameStateFamily

universe u v w uS
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (K : Set N)

/-- Inserting a trivial spectator exactly preserves the actual selected-witness IC. -/
theorem mem_stateSet_iff_trivialAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : 2*r < a) (p : Point b R) (ρ : QState (OriginalBasis (H := H) p)) :
    ρ ∈ stateSet data a ha haR K hr hrR hw p ↔
      (QChannel.addTrivialAncilla _).mapState ρ ∈
        stateSetWithAncilla data a ha haR PUnit.{uS+1} K hr hrR hw p := by
  constructor
  · intro hρ
    obtain ⟨σ,hσ,he⟩ := (mem_stateSet_iff data a ha haR K hr hrR hw p ρ).mp hρ
    apply (mem_stateSetWithAncilla_iff data a ha haR PUnit K hr hrR hw p _).mpr
    refine ⟨(QChannel.addTrivialAncilla _).mapState σ, ?_, ?_⟩
    · change (QChannel.traceLeft PUnit _).mapState
        ((QChannel.addTrivialAncilla _).mapState σ) ∈ witnessSet data a ha haR K r hrR p
      simpa only [QChannel.traceLeft_addTrivialAncilla_state] using hσ
    · rw [QChannel.ancilla_addTrivialAncilla_state, he]
  · intro hρ
    obtain ⟨σ,hσ,he⟩ := (mem_stateSetWithAncilla_iff data a ha haR PUnit K hr hrR hw p _).mp hρ
    apply (mem_stateSet_iff data a ha haR K hr hrR hw p ρ).mpr
    refine ⟨(QChannel.traceLeft PUnit _).mapState σ,hσ,?_⟩
    have h := congrArg (QChannel.traceLeft PUnit _).mapState he
    simpa only [QChannel.traceLeft_ancilla_state,QChannel.traceLeft_addTrivialAncilla_state] using h

/-- Every state with a trivial spectator is the relabeling of its physical marginal. -/
theorem mem_stateSetWithTrivialAncilla_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : 2*r < a) (p : Point b R)
    (ρ : QState (PUnit.{uS+1} × OriginalBasis (H := H) p)) :
    ρ ∈ stateSetWithAncilla data a ha haR PUnit K hr hrR hw p ↔
      (QChannel.traceLeft PUnit _).mapState ρ ∈ stateSet data a ha haR K hr hrR hw p := by
  rw [mem_stateSet_iff_trivialAncilla data a ha haR K hr hrR hw p]
  rw [QChannel.addTrivialAncilla_traceLeft_state]

end TameSelectedStateFamily

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla,
      ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSetWithTrivialAncilla_iff] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
