import ExtendibilityPaper.Quantum.TameSelectedMacroRoundGeometry
import ExtendibilityPaper.Quantum.TameSelectedMacroCircuit
import ExtendibilityPaper.Quantum.TameSelectedMacroTransfer
import ExtendibilityPaper.Quantum.TameMacroTransfer
import ExtendibilityPaper.Quantum.TameQueryLocalizationPoint
import ExtendibilityPaper.Quantum.ImmersedSourceCausalCover
import ExtendibilityPaper.Quantum.ImmersedRoundCausalDichotomy
import ExtendibilityPaper.Quantum.TameSelectedMacroWitnessReadout
import ExtendibilityPaper.Geometry.TameGrowthSelectedCore
import ExtendibilityPaper.Quantum.ImmersedBranchUntouched
import ExtendibilityPaper.Geometry.TameGrowthInactiveQuery

/-!
# Positive tame macro witnesses from the selected outer witness

The actual constructed circuit grows the deep input cut to the width-three
output cut. Every output reference query is either untouched or has a
constructed round comparison. Thus the same physical channel produces a
positive consistent enlarged witness from the original strict width-two
witness, without assuming an extension to the working completion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameSelectedMacroWitness

open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open Geometry.MicroRecipe TameStateFamily TameRoundBranch
open TameMacroCircuit (transfer transfer_support_subset_placed raw_hit_of_transfer_hit transfer_cone_subset_placed)
open TameSelectedMacroCircuit TameSelectedMacroRecovery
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
    (K : Set N) (hK : IsClopen K)
    (g : GeometricData (H := H) (U := U) p r micro K hr hscale)
    (hround : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by positivity) (by linarith)
    ∀ t : ReferenceQuery s U (TameSelectedMacroRecovery.cut p (8*r) K (3*r)) R r,
      RoundCausalOrUntouched ((g.compile data).toFiniteCircuit (by linarith)) hr
        (by linarith) (standardFiniteExtendible hdata) (selectedWitnessRegion b (8*r) K (2*r)) t := by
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
        t.branch hhit (t.patch_subset.trans
          (positive_cut_subset_full_cut p (by positivity) K (by positivity)))
    have hrawactive : ∃ L ∈ g.raw, ∃ j, ((L.gate j).support ∩ A).Nonempty := by
      obtain ⟨L,hL,j,hhit⟩ := hactive
      apply raw_hit_of_transfer_hit p r (by positivity) (by linarith) g.raw
        (by simpa only [c,g.compile_geometric] using hL) j
      simpa only [hpatch] using hhit
    have hy : y ∉ K := TameSelectedMacroTransfer.center_not_mem_fixed_of_gate_hit
      p hK g.raw g.fixed_disjoint y A
      (fun z hz => (hboundary z hz).trans ENNReal.ofReal_lt_top) hrawactive
    have hA : Disjoint A (fixedCylinder K) :=
      TameSelectedMacroTransfer.query_disjoint_fixedCylinder_of_center p hK y hy A
        (fun z hz => (hboundary z hz).trans ENNReal.ofReal_lt_top)
    obtain ⟨branch,hadmit,hq,hrS,hball,hinput,hbufferRound,hconeRaw,hbaseRaw⟩ :=
      TameSelectedMacroRoundGeometry.exists_round_geometry (H := H) p hr hround hbuffer
        g.raw g.length g.supportBound g.support_band y hK hy A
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
      TameSelectedMacroTransfer.exists_source_of_mem_transfer_cone_cut
        p r (by positivity) (by linarith) g.raw K g.fixed_disjoint hA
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
      (initial_cut_subset_witness p K hr)

/-- The unchanged constructed channel sends every selected strict outer
witness to a positive state satisfying every output-cut reference query. -/
theorem output_consistent (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R)
    (K : Set N) (hK : IsClopen K)
    (g : GeometricData (H := H) (U := U) p r micro K hr hscale)
    (hround : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by positivity) (by linarith)
    ∀ σ : s.RegionState (selectedWitnessRegion b (8*r) K (2*r)),
      IsConsistentOn s data (selectedWitnessRegion b (8*r) K (2*r)) r (by linarith) σ →
      IsConsistentOn s data (TameSelectedMacroRecovery.cut p (8*r) K (3*r)) r (by linarith)
        (((g.compile data).channel (by linarith) hdata).mapState
          ((s.restriction (initial_cut_subset_witness p K hr)).mapState σ)) := by
  dsimp only
  exact ((g.compile data).toFiniteCircuit (by linarith)).standard_output_consistent_of_roundCausalOrUntouched
    hr (by linarith) hmicro hmicroMax hdata (initial_cut_subset_witness p K hr)
    (query_dichotomy p data hr hscale K hK g hround hbuffer hdata)

/-- The retained circuit avoids the actual selected depth-three core,
including the original collar over every fixed boundary component. -/
theorem transfer_protected_core {p : Point b R} {r micro : ℝ} {K : Set N}
    {hr : 0 < r} {hscale : 256*r ≤ R}
    (g : GeometricData (H:=H) (U:=U) p r micro K hr hscale) :
    ∀ L ∈ transfer p r (by linarith) (by linarith) g.raw, ∀ j,
      Disjoint (cut p (8*r) K (-3*r)) (L.gate j).support := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_disjoint_selectedCut hu.some (8*r) (8*r)
    (by linarith) (by linarith) K g.raw g.protected_core g.fixed_disjoint

/-- Canonical compilation protects each deeper selected cut with the same gates. -/
theorem compile_protected_cut {p : Point b R} {r micro : ℝ} {K : Set N}
    {hr : 0 < r} {hscale : 256*r ≤ R}
    (g : GeometricData (H:=H) (U:=U) p r micro K hr hscale)
    (data : BallDataOn H U R) {t : ℝ} (ht : t ≤ -3*r) :
    ∀ L ∈ (g.compile data).geometric, ∀ j,
      Disjoint (cut p (8*r) K t) (L.gate j).support := by
  rw [g.compile_geometric]
  intro L hL j
  exact (transfer_protected_core g L hL j).mono_left (cut_mono p (8*r) K ht)

/-- Exact partial trace of every operator on the selected protected cut. -/
theorem compile_preserves_cut_operator {p : Point b R} {r micro : ℝ} {K : Set N}
    {hr : 0 < r} {hscale : 256*r ≤ R}
    (g : GeometricData (H:=H) (U:=U) p r micro K hr hscale)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {t : ℝ} (ht : t ≤ -3*r)
    (X : Operator ((workingSource H p (8*r) (by linarith) (by linarith)).RegionBasis
      (cut p (8*r) K (-2*r)))) :
    ((workingSource H p (8*r) (by linarith) (by linarith)).restriction
      (cut_mono p (8*r) K (by linarith : t ≤ 3*r))).toLinearMap
        (((g.compile data).channel hrR hdata).toLinearMap X) =
      ((workingSource H p (8*r) (by linarith) (by linarith)).restriction
        (cut_mono p (8*r) K (by linarith : t ≤ -2*r))).toLinearMap X :=
  (g.compile data).readout_untouched hrR hdata
    (cut_mono p (8*r) K (by linarith)) (cut_mono p (8*r) K (by linarith))
    (compile_protected_cut g data ht) X

/-- The selected protected cut in original occurrence coordinates. -/
def coreReadout (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hwR : 8*r < R) {t : ℝ} (ht : t ≤ -3*r) :
    QChannel (OriginalBasis (H:=H) p)
      ((workingSource H p (8*r) (by positivity) hwR).RegionBasis (cut p (8*r) K t)) :=
  TameSelectedMacroWitnessReadout.deepReadout p (8*r) (by positivity) hwR
    (cut_subset_visible p (by positivity) K (by linarith))

/-- One physical channel supplies both ordinary and correlated positive
selected output witnesses, for every input working width. The very same
channel preserves every selected protected core on arbitrary input densities. -/
theorem exists_original_witness_channel_full (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (K : Set N) (hK : IsClopen K) :
    let hrR : r ≤ R := by have := construction_scale hr hscale; linarith
    let hwR := working_width_lt hr hscale
    let s := workingSource H p (8*r) (by positivity) hwR
    ∃ Ψ : QChannel (OriginalBasis (H:=H) p) (s.RegionBasis (cut p (8*r) K (3*r))),
      (∀ (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (OriginalBasis (H:=H) p)),
        ρ ∈ TameSelectedStateFamily.stateSet data a ha haR K hr hrR hwa p →
          IsConsistentOn s data (cut p (8*r) K (3*r)) r hrR (Ψ.mapState ρ)) ∧
      (∀ (A : Type*) [Fintype A] [DecidableEq A]
        (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
        (ρ : QState (A × OriginalBasis (H:=H) p)),
        ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hwa p →
          (Ψ.ancilla A).mapState ρ ∈
            (constraints s data (cut p (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A) ∧
      ∀ (t : ℝ) (ht : t ≤ -3*r) (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × OriginalBasis (H:=H) p)),
        ((s.restriction (cut_mono p (8*r) K (by linarith : t ≤ 3*r))).ancilla A).mapState
          ((Ψ.ancilla A).mapState ρ) =
            ((coreReadout p K hr hwR ht).ancilla A).mapState ρ := by
  dsimp only
  have hconstruction := construction_scale hr hscale
  have hrR : r ≤ R := by linarith
  have hwR := working_width_lt hr hscale
  obtain ⟨g⟩ := exists_geometricData (H:=H) p hr hconstruction hmicro hmicroMax hbuffer K hK
  let Φ := (g.compile data).channel hrR hdata
  have hΦ := output_consistent p data hr hconstruction K hK g hscale hmicro hmicroMax hbuffer hdata
  have hD : cut p (8*r) K (-2*r) ⊆ visibleRegion b (8*r) :=
    cut_subset_visible p (by positivity) K (by linarith)
  refine ⟨TameSelectedMacroWitnessReadout.channel p (8*r) (by positivity) hwR hD Φ, ?_, ?_, ?_⟩
  · exact TameSelectedMacroWitnessReadout.channel_consistent_of_width
      p (8*r) (by positivity) hwR hD Φ data K hr hrR (by linarith) hΦ
  · intro A _ _ a ha haR hwa ρ hρ
    exact TameSelectedMacroWitnessReadout.channel_consistent_ancilla_of_width
      p (8*r) (by positivity) hwR hD Φ data K hr hrR (by linarith) hΦ
      a ha haR hwa A ρ hρ
  · intro t ht A _ _ ρ
    exact TameSelectedMacroWitnessReadout.channel_preserves_core_ancilla
      p (8*r) (by positivity) hwR hD Φ
      (cut_mono p (8*r) K (by linarith : t ≤ -2*r))
      (cut_mono p (8*r) K (by linarith : t ≤ 3*r))
      (compile_preserves_cut_operator g data hrR hdata ht) A ρ

end ExtendibilityPaper.TameSelectedMacroWitness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameSelectedMacroWitness.construction_scale,
      ``ExtendibilityPaper.TameSelectedMacroWitness.query_dichotomy,
      ``ExtendibilityPaper.TameSelectedMacroWitness.output_consistent,
      ``ExtendibilityPaper.TameSelectedMacroWitness.transfer_protected_core,
      ``ExtendibilityPaper.TameSelectedMacroWitness.compile_protected_cut,
      ``ExtendibilityPaper.TameSelectedMacroWitness.compile_preserves_cut_operator,
      ``ExtendibilityPaper.TameSelectedMacroWitness.coreReadout,
      ``ExtendibilityPaper.TameSelectedMacroWitness.exists_original_witness_channel_full] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
