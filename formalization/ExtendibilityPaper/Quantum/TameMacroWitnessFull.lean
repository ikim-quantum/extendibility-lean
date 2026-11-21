import ExtendibilityPaper.Quantum.TameMacroWitness

/-!
# One tame witness channel with all consistency and core conclusions

The same constructed channel supplies ordinary and correlated positive
witnesses and preserves every protected joint core marginal.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameMacroWitness

open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open Geometry.MicroRecipe TameStateFamily TameRoundBranch TameMacroCircuit
open ImmersedConstraints ImmersedBranchCircuit.LayerCircuit

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- A single physical channel provides ordinary and spectator consistency,
uniformly in the input working width, and preserves the protected joint core
on arbitrary input densities. -/
theorem exists_original_witness_channel_full (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR : r ≤ R := by have := construction_scale hr hscale; linarith
    let hwR := working_width_lt hr hscale
    let s := workingSource H p (8*r) (by positivity) hwR
    ∃ Ψ : QChannel (OriginalBasis (H := H) p)
        (s.RegionBasis (TameMacroRecovery.cut p (8*r) (3*r))),
      (∀ (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (OriginalBasis (H := H) p)),
        ρ ∈ stateSet data a ha haR hr hrR hwa p →
          IsConsistentOn s data (TameMacroRecovery.cut p (8*r) (3*r)) r hrR (Ψ.mapState ρ)) ∧
      (∀ (A : Type*) [Fintype A] [DecidableEq A]
        (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (A × OriginalBasis (H := H) p)),
        ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints s data (TameMacroRecovery.cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A) ∧
      ∀ (t : ℝ) (ht : t ≤ -3*r) (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × OriginalBasis (H := H) p)),
        ((s.restriction (TameMacroRecovery.cut_mono p (8*r)
          (by linarith : t ≤ 3*r))).ancilla A).mapState ((Ψ.ancilla A).mapState ρ) =
          ((TameMacroWitnessReadout.coreReadout p hr hwR ht).ancilla A).mapState ρ := by
  dsimp only
  have hconstruction := construction_scale hr hscale
  have hrR : r ≤ R := by linarith
  have hwR := working_width_lt hr hscale
  obtain ⟨g⟩ := exists_geometricData (H := H) p hr hconstruction hmicro hmicroMax hbuffer
  let Φ := (g.compile data).channel hrR hdata
  have hΦ := output_consistent p data hr hconstruction g hscale hmicro hmicroMax hbuffer hdata
  refine ⟨TameMacroWitnessReadout.channel p hr hwR Φ, ?_, ?_, ?_⟩
  · exact TameMacroWitnessReadout.channel_consistent_of_width p hr hwR Φ data hrR hΦ
  · intro A _ _ a ha haR hwa ρ hρ
    exact TameMacroWitnessReadout.channel_consistent_ancilla p hr hwR Φ data hrR hΦ
      a ha haR hwa A ρ hρ
  · intro t ht A _ _ ρ
    exact TameMacroWitnessReadout.channel_preserves_cut p hr hwR Φ ht
      (g.compile_preserves_cut data hrR hdata ht) A ρ

end ExtendibilityPaper.TameMacroWitness

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_full
  unless (← getEnv).contains decl do
    throwError "Missing declaration {decl}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms decl do
    unless allowed.contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
