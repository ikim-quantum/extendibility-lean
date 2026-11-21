import ExtendibilityPaper.Geometry.WorkingCollarSelectedLift
import ExtendibilityPaper.Quantum.TameAnchoredChannel
import ExtendibilityPaper.Quantum.TameSelectedMacroRecovery
import ExtendibilityPaper.Quantum.TameSelectedWitnessRestriction
import ExtendibilityPaper.Quantum.TameSelectedStateFamilyWidth

/-! # Selected witnesses for the existing physical anchor

An actual open restriction of the same anchor provides selected-witness
containment. Its readout is the existing partial trace and source-coordinate
channel, now applied to the selected host. No macro channel is chosen here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
variable (a : Anchor p hr hw)

/-- The actual existing anchor has selected-witness containment on an open
neighborhood, for every pair with stationary boundary map and normal. -/
theorem exists_open_selectedWitness :
    ∃ V : Set (Point b R), IsOpen V ∧ p∈V ∧ V⊆a.domain ∧
      ∀ q s : a.domain, q.val∈V → s.val∈V → ∀ K : Set N,
        (∀ n∈K, q.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          q.val.normal.map n=p.normal.map n) →
        (∀ n∈K, s.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          s.val.normal.map n=p.normal.map n) →
        (a.embedding (H:=H) q s).map '' selectedWitnessRegion b (3*r) K (2*r) ⊆
          TameSelectedMacroRecovery.cut q.val (8*r) K (3*r) := by
  obtain ⟨V,hV,hpV,hVW,hselected⟩ := p.exists_open_anchored_selectedWitness hr hw
    a.domain a.isOpen_domain a.mem_domain a.map a.continuous_map
    (fun q => (a.closed_map q).injective) a.physical a.base a.cover a.height
  refine ⟨V,hV,hpV,hVW,?_⟩
  intro q s hq hs K hqfix hsfix
  exact (hselected ⟨q.val,hq⟩ ⟨s.val,hs⟩ K hqfix hsfix).trans
    (TameSelectedMacroRecovery.selectedWitness_subset_cut q.val (by linarith) hw K
      (by linarith : 0≤3*r) le_rfl)

variable (q s : a.domain) (K : Set N)
variable (hselected : (a.embedding (H:=H) q s).map '' selectedWitnessRegion b (3*r) K (2*r) ⊆
  TameSelectedMacroRecovery.cut q.val (8*r) K (3*r))

/-- The same physical nearby readout formula on the actual selected host. -/
def selectedReadout :
    QChannel ((workingSource H q.val (8*r) (by linarith) hw).RegionBasis
      (TameSelectedMacroRecovery.cut q.val (8*r) K (3*r))) (OriginalBasis (H:=H) s.val) :=
  TameNearbyWitnessRestriction.channel (a.embedding q s)
    (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K hselected)

/-- Reading from the full host after restricting to the selected host is
literally the original nearby readout, on every operator. -/
theorem selectedReadout_fullRestriction
    (X : Operator ((workingSource H q.val (8*r) (by linarith) hw).RegionBasis
      (TameMacroRecovery.cut q.val (8*r) (3*r)))) :
    (a.selectedReadout q s K hselected).toLinearMap
      (((workingSource H q.val (8*r) (by linarith) hw).restriction
        (TameSelectedMacroRecovery.positive_cut_subset_full_cut q.val (by linarith) K
          (by linarith : 0≤3*r))).toLinearMap X) =
      (TameNearbyWitnessRestriction.channel (a.embedding q s)
        (TameNearbyWitnessRestriction.visible_subset_host (a.embedding q s) hr
          (a.embedding_witness q s))).toLinearMap X :=
  TameNearbyWitnessRestriction.channel_restrict (a.embedding q s)
    (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K hselected)
    (TameSelectedMacroRecovery.positive_cut_subset_full_cut q.val (by linarith) K
      (by linarith : 0≤3*r)) X

/-- The same restriction identity retains arbitrary spectator correlations. -/
theorem selectedReadout_fullRestriction_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H q.val (8*r) (by linarith) hw).RegionBasis
      (TameMacroRecovery.cut q.val (8*r) (3*r)))) :
    ((a.selectedReadout q s K hselected).ancilla A).toLinearMap
      ((((workingSource H q.val (8*r) (by linarith) hw).restriction
        (TameSelectedMacroRecovery.positive_cut_subset_full_cut q.val (by linarith) K
          (by linarith : 0≤3*r))).ancilla A).toLinearMap X) =
      ((TameNearbyWitnessRestriction.channel (a.embedding q s)
        (TameNearbyWitnessRestriction.visible_subset_host (a.embedding q s) hr
          (a.embedding_witness q s))).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (a.selectedReadout_fullRestriction q s K hselected (Matrix.bipartiteBlock X i j)) x) y

/-- Any positive consistent density on the actual selected host has a
selected-IC output under this literal nearby readout. -/
theorem selectedReadout_mem_stateSet (data : BallDataOn H U R) (hrR : r≤R)
    (σ : (workingSource H q.val (8*r) (by linarith) hw).RegionState
      (TameSelectedMacroRecovery.cut q.val (8*r) K (3*r)))
    (hσ : IsConsistentOn (workingSource H q.val (8*r) (by linarith) hw) data
      (TameSelectedMacroRecovery.cut q.val (8*r) K (3*r)) r hrR σ) :
    (a.selectedReadout q s K hselected).mapState σ ∈
      TameSelectedStateFamily.stateSet data (8*r) (by linarith) hw K hr hrR (by linarith) s.val := by
  have h := TameSelectedWitnessRestriction.channel_mem_stateSet (a.embedding q s) K
    (a.embedding_closed q s).isEmbedding data hr hrR (by linarith : 2*r<3*r) hselected σ hσ
  rw [TameSelectedStateFamily.stateSet_width_eq (by linarith : 0≤3*r)
    (by linarith : 3*r<R) (by linarith : 0≤8*r) hw data K hr hrR
    (by linarith : 2*r<3*r) (by linarith : 2*r<8*r) s.val] at h
  exact h

/-- One channel works for every finite spectator and its full joint density. -/
theorem selectedReadout_mem_stateSetWithAncilla (data : BallDataOn H U R) (hrR : r≤R)
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (A × (workingSource H q.val (8*r)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) 8) hr.le) hw).RegionBasis
      (TameSelectedMacroRecovery.cut q.val (8*r) K (3*r))))
    (hσ : σ ∈ (constraints (workingSource H q.val (8*r)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) 8) hr.le) hw) data
      (TameSelectedMacroRecovery.cut q.val (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A) :
    ((a.selectedReadout q s K hselected).ancilla A).mapState σ ∈
      TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by linarith) hw A K hr hrR
        (by linarith) s.val := by
  have h := TameSelectedWitnessRestriction.channel_mem_stateSetWithAncilla (a.embedding q s) K
    (a.embedding_closed q s).isEmbedding data hr hrR (by linarith : 2*r<3*r) hselected A σ hσ
  rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq (by linarith : 0≤3*r)
    (by linarith : 3*r<R) (by linarith : 0≤8*r) hw data A K hr hrR
    (by linarith : 2*r<3*r) (by linarith : 2*r<8*r) s.val] at h
  exact h

end ExtendibilityPaper.TameAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_selectedWitness,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_fullRestriction,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_fullRestriction_ancilla,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_mem_stateSet,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_mem_stateSetWithAncilla] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
