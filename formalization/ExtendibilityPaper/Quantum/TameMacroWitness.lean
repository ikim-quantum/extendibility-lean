import ExtendibilityPaper.Quantum.TameMacroRoundGeometry
import ExtendibilityPaper.Quantum.TameMacroTransfer
import ExtendibilityPaper.Quantum.TameQueryLocalizationPoint
import ExtendibilityPaper.Quantum.ImmersedSourceCausalCover
import ExtendibilityPaper.Quantum.ImmersedRoundCausalDichotomy
import ExtendibilityPaper.Quantum.TameMacroWitnessReadout
import ExtendibilityPaper.Quantum.TameMacroCircuitCore
import ExtendibilityPaper.Geometry.TameGrowthInactiveQuery

/-!
# Positive tame macro witnesses from the ordinary outer witness

The actual constructed circuit grows the deep input cut to the width-three
output cut. Every output reference query is either untouched or has a
constructed round comparison. Thus the same physical channel produces a
positive consistent enlarged witness from the original strict width-two
witness, without assuming an extension to the working completion.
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

/-- The round-comparison scale implies the original circuit construction
scale, with the same reference radius. -/
theorem construction_scale {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R) :
    256*r ≤ R := by
  have hL := causalRoundFactor_pos (macroRoundHorizontalFactor m) (13/2)
  have hC : 256 ≤ causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2) := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor (macroRoundHorizontalFactor m) (13/2))]
  exact (mul_le_mul_of_nonneg_right hC hr.le).trans hscale

/-- Every complete output query of the retained circuit has an actual round
causal cover or is an untouched original input-witness query. -/
theorem query_dichotomy (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R)
    (g : GeometricData (H := H) (U := U) p r micro hr hscale)
    (hround : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by positivity) (by linarith)
    ∀ t : ReferenceQuery s U (TameMacroRecovery.cut p (8*r) (3*r)) R r,
      RoundCausalOrUntouched ((g.compile data).toFiniteCircuit (by linarith)) hr
        (by linarith) (standardFiniteExtendible hdata) (witnessRegion b (8*r) (2*r)) t := by
  dsimp only
  classical
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let s := workingSource H p (8*r) (by positivity) (by linarith)
  let c := g.compile data
  have hrR : r ≤ R := by linarith
  intro t
  by_cases hactive : ∃ L ∈ c.geometric, ∃ j,
      ((L.gate j).support ∩ t.branch.patch).Nonempty
  · have hstrip : ∀ L ∈ g.raw, ∀ j, (L.gate j).support ⊆
        Set.univ ×ˢ Icc (-5*r/2) (7*r/2) := by
      intro L hL j z hz
      have hz' := (g.support_band L hL j hz).2
      exact ⟨mem_univ _,by linarith [hz'.1],by linarith [hz'.2]⟩
    have hhit : (t.branch.patch ∩ placedSourceSet p (8*r) (8*r)
        (Set.univ ×ˢ Icc (-5*r/2) (7*r/2))).Nonempty := by
      obtain ⟨L,hL,j,z,hzg,hzq⟩ := hactive
      refine ⟨z,hzq,?_⟩
      apply transfer_support_subset_placed p r (by positivity) (by linarith) g.raw hstrip L
        (by simpa only [c,g.compile_geometric] using hL) j hzg
    obtain ⟨y,A,hpatch,hband,hboundary,hdiam,_,htop⟩ :=
      TameQueryLocalizationPoint.exists_source_localization_of_active_cut p hr hscale
        t.branch hhit t.patch_subset
    have hrawactive : ∃ L ∈ g.raw, ∃ j, ((L.gate j).support ∩ A).Nonempty := by
      obtain ⟨L,hL,j,hhit⟩ := hactive
      apply raw_hit_of_transfer_hit p r (by positivity) (by linarith) g.raw
        (by simpa only [c,g.compile_geometric] using hL) j
      simpa only [hpatch] using hhit
    obtain ⟨branch,hadmit,hq,hrS,hball,hinput,hbufferRound,hconeRaw,hbaseRaw⟩ :=
      TameMacroRoundGeometry.exists_round_geometry (H := H) p hr hround hbuffer
        g.raw g.length g.supportBound g.support_band y A
        (fun z hz => (hboundary z hz).le)
        (fun z hz z' hz' => (hdiam z hz z' hz').le) htop hrawactive
    have hcone : c.geometric.cone t.branch.patch ⊆ branch.patch := by
      rw [show c.geometric = transfer p r (by positivity) (by linarith) g.raw from
        g.compile_geometric data]
      exact (transfer_cone_subset_placed p r (by positivity) (by linarith) g.raw
        hpatch.subset).trans hconeRaw
    left
    refine ⟨c.roundCausalCover_of_sourceBounds hr hrR hdata _ t branch hq hadmit hcone
      _ _ hrS hball hinput ?_ hbufferRound⟩
    intro z hz
    have hzcone : z ∈ (transfer p r (by positivity) (by linarith) g.raw).cone
        t.branch.patch := by
      simpa only [c,g.compile_geometric] using hz.2
    obtain ⟨z₀,hz₀,_,ht,hphysical,_⟩ :=
      exists_source_of_mem_transfer_cone_cut p r (by positivity) (by linarith) g.raw
        hpatch.subset hzcone hz.1
    change ‖p.completedMap (8*r) z - _‖ ≤ _
    rw [hphysical]
    exact hbaseRaw z₀ hz₀ ht
  · have hdis : ∀ L ∈ c.geometric, ∀ j, Disjoint t.branch.patch (L.gate j).support := by
      intro L hL j
      apply Set.disjoint_left.mpr
      intro z hzq hzg
      exact hactive ⟨L,hL,j,z,hzg,hzq⟩
    right
    refine ⟨?_,c.toFiniteCircuit_query_untouched hrR t hdis⟩
    exact (c.geometric_transforms.inactive_query_subset_initial t.patch_subset hdis).trans
      (initial_cut_subset_witness p hr)

/-- The unchanged constructed channel sends every ordinary strict outer
witness to a positive state satisfying every output-cut reference query. -/
theorem output_consistent (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R)
    (g : GeometricData (H := H) (U := U) p r micro hr hscale)
    (hround : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by positivity) (by linarith)
    ∀ σ : s.RegionState (witnessRegion b (8*r) (2*r)),
      IsConsistentOn s data (witnessRegion b (8*r) (2*r)) r (by linarith) σ →
      IsConsistentOn s data (TameMacroRecovery.cut p (8*r) (3*r)) r (by linarith)
        (((g.compile data).channel (by linarith) hdata).mapState
          ((s.restriction (initial_cut_subset_witness p hr)).mapState σ)) := by
  dsimp only
  exact ((g.compile data).toFiniteCircuit (by linarith)).standard_output_consistent_of_roundCausalOrUntouched
    hr (by linarith) hmicro hmicroMax hdata (initial_cut_subset_witness p hr)
    (query_dichotomy p data hr hscale g hround hbuffer hdata)

/-- One physical channel is chosen before the positive input witness and
before its spectator. The only input consistency is on the ordinary strict
width-two witness, and the output is a full width-three-cut witness. -/
theorem exists_witness_channel (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by positivity) (working_width_lt hr hscale)
    ∃ Φ : QChannel (s.RegionBasis (TameMacroRecovery.cut p (8*r) (-2*r)))
        (s.RegionBasis (TameMacroRecovery.cut p (8*r) (3*r))),
      (∀ σ : s.RegionState (witnessRegion b (8*r) (2*r)),
        IsConsistentOn s data (witnessRegion b (8*r) (2*r)) r
          (by have := construction_scale hr hscale; linarith) σ →
        IsConsistentOn s data (TameMacroRecovery.cut p (8*r) (3*r)) r
          (by have := construction_scale hr hscale; linarith)
          (Φ.mapState ((s.restriction (initial_cut_subset_witness p hr)).mapState σ))) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × s.RegionBasis (witnessRegion b (8*r) (2*r)))),
        ρ ∈ (constraints s data (witnessRegion b (8*r) (2*r)) r
          (by have := construction_scale hr hscale; linarith)).witnessStatesWithAncilla A →
        (Φ.ancilla A).mapState
            (((s.restriction (initial_cut_subset_witness p hr)).ancilla A).mapState ρ) ∈
          (constraints s data (TameMacroRecovery.cut p (8*r) (3*r)) r
            (by have := construction_scale hr hscale; linarith)).witnessStatesWithAncilla A := by
  dsimp only
  have hconstruction := construction_scale hr hscale
  obtain ⟨g⟩ := exists_geometricData (H := H) p hr hconstruction hmicro hmicroMax hbuffer
  let Φ := (g.compile data).channel (by linarith) hdata
  have hΦ := output_consistent p data hr hconstruction g hscale hmicro hmicroMax hbuffer hdata
  refine ⟨Φ,hΦ,?_⟩
  exact witness_output_consistent_ancilla _ data (by linarith)
    (initial_cut_subset_witness p hr) Φ hΦ

/-- A fixed physical channel on the original spin factors constructs the
enlarged witness for every actual information-convex state. Changing working
coordinates and adjoining a finite spectator do not change the channel. -/
theorem exists_original_witness_channel (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR : r ≤ R := by have := construction_scale hr hscale; linarith
    let s := workingSource H p (8*r) (by positivity) (working_width_lt hr hscale)
    ∃ Ψ : QChannel (OriginalBasis (H := H) p)
        (s.RegionBasis (TameMacroRecovery.cut p (8*r) (3*r))),
      (∀ (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (OriginalBasis (H := H) p)),
        ρ ∈ stateSet data a ha haR hr hrR hwa p →
          IsConsistentOn s data (TameMacroRecovery.cut p (8*r) (3*r)) r hrR (Ψ.mapState ρ)) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (A × OriginalBasis (H := H) p)),
        ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints s data (TameMacroRecovery.cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A := by
  dsimp only
  have hconstruction := construction_scale hr hscale
  obtain ⟨g⟩ := exists_geometricData (H := H) p hr hconstruction hmicro hmicroMax hbuffer
  let Φ := (g.compile data).channel (by linarith) hdata
  have hΦ := output_consistent p data hr hconstruction g hscale hmicro hmicroMax hbuffer hdata
  exact TameMacroWitnessReadout.exists_uniform_channel p hr (working_width_lt hr hscale)
    Φ data (by have := construction_scale hr hscale; linarith) hΦ

/-- The same physical channel simultaneously constructs positive enlarged
witnesses and retains every protected joint core marginal. The latter identity
holds on arbitrary input densities, even outside the information convex. -/
theorem exists_original_witness_channel_with_core (p : Point b R) (data : BallDataOn H U R)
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
  refine ⟨TameMacroWitnessReadout.channel p hr hwR Φ,?_,?_⟩
  · intro A _ _ a ha haR hwa ρ hρ
    exact TameMacroWitnessReadout.channel_consistent_ancilla p hr hwR Φ data hrR hΦ
      a ha haR hwa A ρ hρ
  · intro t ht A _ _ ρ
    exact TameMacroWitnessReadout.channel_preserves_cut p hr hwR Φ ht
      (g.compile_preserves_cut data hrR hdata ht) A ρ

end ExtendibilityPaper.TameMacroWitness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroWitness.construction_scale,
      ``ExtendibilityPaper.TameMacroWitness.query_dichotomy,
      ``ExtendibilityPaper.TameMacroWitness.output_consistent,
      ``ExtendibilityPaper.TameMacroWitness.exists_witness_channel,
      ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel,
      ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_with_core] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
