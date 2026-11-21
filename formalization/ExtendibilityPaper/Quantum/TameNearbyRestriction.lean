import ExtendibilityPaper.Quantum.TameNearbyComparisonGeometry
import ExtendibilityPaper.Quantum.TameNearbyWitnessRestriction
import ExtendibilityPaper.Quantum.TameStateFamilyWidth

/-! The actual nearby restriction map of manuscript `eq:restrict-ICS`.
The open neighborhood, entire witness embedding, and physical readout are
constructed before any spectator or density matrix is supplied. The source
state has a full positive consistency witness on the larger macro output. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyRestriction
open Geometry Geometry.TameParameterSpace TameStateFamily TameMacroRecovery
open ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- Genuine nearby restriction from the enlarged visible cut, using its full
outer witness. In particular, neither source-sheet inclusions nor preservation
of consistency are additional hypotheses of this theorem. -/
theorem exists_open_restriction (data : BallDataOn H U R) (p : Point b R)
    {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    let s := workingSource H p (8*r) (by linarith) hwidth
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (_hp : p ∈ O)
      (Φ : ∀ q : O, QChannel (s.RegionBasis (cut p (8*r) r))
        (OriginalBasis (H := H) q.val)),
      ∀ (q : O) (A : Type uA) [Fintype A] [DecidableEq A],
        MapsTo ((Φ q).ancilla A).mapState
          ((constraints s data (cut p (8*r) (3*r)) r (by linarith)).informationConvexWithAncilla A
            (s.regionSites_mono (cut_mono p (8*r) (by linarith : r ≤ 3*r))))
          (stateSetWithAncilla data (8*r) (by linarith) hwidth A hr
            (by linarith) (by linarith) q.val) := by
  intro s
  obtain ⟨O,hO,hp,E,_,hemb,_,hW,hV,_,_⟩ :=
    TameNearbySourceEmbedding.exists_open_macro_witness_embeddings H p hr hwidth
  let Φ (q : O) : QChannel (s.RegionBasis (cut p (8*r) r))
      (OriginalBasis (H := H) q.val) := TameNearbyWitnessRestriction.channel (E q) (hV q)
  refine ⟨O,hO,hp,Φ,?_⟩
  intro q A _ _ ρ hρ
  have h := TameNearbyWitnessRestriction.channel_mem_of_informationConvexWithAncilla
    (E q) (hemb q).isEmbedding data hr (by linarith) (by linarith)
    (hV q) (cut_mono p (8*r) (by linarith : r ≤ 3*r)) (hW q) A ρ hρ
  have hwidthEq := stateSetWithAncilla_width_eq
    (a := 4*r) (c := 8*r) (by linarith) (by linarith)
    (by linarith) hwidth data A hr (by linarith)
    (by linarith) (by linarith) q.val
  rw [hwidthEq] at h
  exact h

/-- Reading the full macro output also yields the nearby original IC. The
physical channel is the previous visible readout after one literal partial
trace, and is uniform over every correlated spectator. -/
theorem exists_open_host_restriction (data : BallDataOn H U R) (p : Point b R)
    {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    let s := workingSource H p (8*r) (by linarith) hwidth
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (_hp : p ∈ O)
      (Φ : ∀ q : O, QChannel (s.RegionBasis (cut p (8*r) (3*r)))
        (OriginalBasis (H := H) q.val)),
      ∀ (q : O) (A : Type uA) [Fintype A] [DecidableEq A],
        MapsTo ((Φ q).ancilla A).mapState
          ((constraints s data (cut p (8*r) (3*r)) r (by linarith)).witnessStatesWithAncilla A)
          (stateSetWithAncilla data (8*r) (by linarith) hwidth A hr
            (by linarith) (by linarith) q.val) := by
  intro s
  obtain ⟨O,hO,hp,E,_,hemb,_,hW,_,_,_⟩ :=
    TameNearbySourceEmbedding.exists_open_macro_witness_embeddings H p hr hwidth
  let Φ (q : O) : QChannel (s.RegionBasis (cut p (8*r) (3*r)))
      (OriginalBasis (H := H) q.val) := TameNearbyWitnessRestriction.channel (E q)
        (TameNearbyWitnessRestriction.visible_subset_host (E q) hr (hW q))
  refine ⟨O,hO,hp,Φ,?_⟩
  intro q A _ _ ρ hρ
  have h := TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla
    (E q) (hemb q).isEmbedding data hr (by linarith) (by linarith) (hW q) A ρ hρ
  have hwidthEq := stateSetWithAncilla_width_eq
    (a := 4*r) (c := 8*r) (by linarith) (by linarith)
    (by linarith) hwidth data A hr (by linarith)
    (by linarith) (by linarith) q.val
  rw [hwidthEq] at h
  exact h

end ExtendibilityPaper.TameNearbyRestriction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyRestriction.exists_open_restriction,
      ``ExtendibilityPaper.TameNearbyRestriction.exists_open_host_restriction] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
