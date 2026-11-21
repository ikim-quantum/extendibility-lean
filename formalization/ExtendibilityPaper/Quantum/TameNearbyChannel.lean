import ExtendibilityPaper.MainScales
import ExtendibilityPaper.Quantum.TameMacroWitness
import ExtendibilityPaper.Quantum.TameNearbyCoreGeometry
import ExtendibilityPaper.Quantum.TameNearbyWitnessRestriction
import ExtendibilityPaper.Quantum.TameStateFamilyWidth

/-! Actual nearby CPTP comparisons from the original microscopic extendibility
hypothesis. Macro growth constructs a positive full consistency witness, and
the actual nearby source embedding gives its literal original-coordinate
readout. This proves preservation; inverse and triangle laws are separate. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyChannel
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- Dimension-only scale constants and genuine local data construct a nearby
physical channel. The same channel preserves every correlated information
convex, with no assumed circuit, geometric enclosure, or larger witness. -/
theorem exists_open_channel (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (_hp : p ∈ O)
      (Φ : ∀ q : O, QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) q.val)),
      (∀ q : O, MapsTo (Φ q).mapState
        (stateSet data (8*r) (by linarith) hw hr hrR (by linarith) p)
        (stateSet data (8*r) (by linarith) hw hr hrR (by linarith) q.val)) ∧
      ∀ (q : O) (A : Type uA) [Fintype A] [DecidableEq A],
        MapsTo ((Φ q).ancilla A).mapState
          (stateSetWithAncilla data (8*r) (by linarith) hw A hr hrR (by linarith) p)
          (stateSetWithAncilla data (8*r) (by linarith) hw A hr hrR (by linarith) q.val) := by
  intro hw hrR
  obtain ⟨Ψ,hΨ,hΨA⟩ := TameMacroWitness.exists_original_witness_channel p data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hbuffer hdata
  obtain ⟨O,hO,hp,E,_,hemb,_,_,_,hW,_,_⟩ :=
    TameNearbyCoreGeometry.exists_open_core_embeddings H p hr hw
  let readout (q : O) := TameNearbyWitnessRestriction.channel (E q)
    (TameNearbyWitnessRestriction.visible_subset_host (E q) hr (hW q))
  let Φ (q : O) := (readout q).comp Ψ
  refine ⟨O,hO,hp,Φ,?_,?_⟩
  · intro q ρ hρ
    change ((readout q).comp Ψ).mapState ρ ∈ _
    rw [QChannel.mapState_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSet (E q) (hemb q).isEmbedding
      data hr hrR (by linarith) (hW q) (Ψ.mapState ρ)
      (hΨ (8*r) (by linarith) hw (by linarith) ρ hρ)
    have heq := stateSet_width_eq (a := 4*r) (c := 8*r)
      (by linarith) (by linarith) (by linarith) hw data hr hrR
      (by linarith) (by linarith) q.val
    rw [heq] at h
    exact h
  · intro q A _ _ ρ hρ
    change (((readout q).comp Ψ).ancilla A).mapState ρ ∈ _
    rw [QChannel.mapState_ancilla_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla
      (E q) (hemb q).isEmbedding data hr hrR (by linarith) (hW q) A
      ((Ψ.ancilla A).mapState ρ) (hΨA A (8*r) (by linarith) hw (by linarith) ρ hρ)
    have heq := stateSetWithAncilla_width_eq (a := 4*r) (c := 8*r)
      (by linarith) (by linarith) (by linarith) hw data A hr hrR
      (by linarith) (by linarith) q.val
    rw [heq] at h
    exact h

end ExtendibilityPaper.TameNearbyChannel

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyChannel.exists_open_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
