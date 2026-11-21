import ExtendibilityPaper.Quantum.ImmersedBranchReadout
import ExtendibilityPaper.Quantum.ImmersedConstraints

/-!
# Positive local witnesses inside an admitted ball branch

The supplied reference on one admitted ball branch satisfies every smaller
ball-section test geometrically contained in that branch. The tests may have
different centers and different admitted original hosts. Full overlap
consistency of the ball data proves their reference agreement. Restricting
this actual density matrix supplies positive local witnesses on all source
subregions; no global witness is used.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.BallSection
open FiniteSystem Matrix
universe u v w
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]
variable {s : Source H P} {center d : E} {q r : ℝ}

/-- Containment of complete source branches implies containment of the full
physical balls, not merely of their occupied spin sites. -/
theorem ball_subset_of_patch_subset (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) : Metric.ball d r ⊆ Metric.ball center q := by
  intro x hx
  have hh := b.map_mem_ball (hc (show c.section ⟨x, hx⟩ ∈ c.patch from ⟨⟨x, hx⟩, rfl⟩))
  simpa only [c.right_inverse] using hh

/-- Within an embedded branch, a smaller branch contains exactly the source
points whose physical images lie in its ball. Other source sheets play no role. -/
theorem patch_eq_inter_preimage (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) : c.patch = b.patch ∩ s.map ⁻¹' Metric.ball d r := by
  apply Set.Subset.antisymm
  · intro p hp
    exact ⟨hc hp, c.map_mem_ball hp⟩
  · rintro p ⟨hp, hx⟩
    let x : ↥(Metric.ball d r) := ⟨s.map p, hx⟩
    have hcx : c.section x ∈ c.patch := ⟨x, rfl⟩
    exact ⟨x, b.map_injective_on_patch (hc hcx) hp (c.right_inverse x)⟩

variable [ProperSpace E] [CompactSpace P]

theorem basisEquiv_apply_occurrenceEquiv (b : BallSection s center q)
    (ψ : s.RegionBasis b.patch) (i : s.regionSites b.patch) :
    b.basisEquiv ψ (b.occurrenceEquiv i) = ψ i := by
  change ψ (b.occurrenceEquiv.symm (b.occurrenceEquiv i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ (b.occurrenceEquiv.symm_apply_apply i))

theorem basisEquiv_symm_apply (b : BallSection s center q)
    (ψ : H.RegionBasis (Metric.ball center q) Metric.isBounded_ball)
    (i : s.regionSites b.patch) :
    b.basisEquiv.symm ψ i = ψ (b.occurrenceEquiv i) := by
  have hh := congrFun (b.basisEquiv.apply_symm_apply ψ) (b.occurrenceEquiv i)
  rw [b.basisEquiv_apply_occurrenceEquiv] at hh
  exact hh

theorem nested_mem_iff (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) (i : s.regionSites b.patch) :
    i.val ∈ s.regionSites c.patch ↔
      (b.occurrenceEquiv i).val ∈ H.regionSites (Metric.ball d r) Metric.isBounded_ball := by
  rw [s.mem_regionSites, b.patch_eq_inter_preimage c hc]
  change (i.val.val.2 ∈ b.patch ∧ s.map i.val.val.2 ∈ Metric.ball d r) ↔ _
  rw [and_iff_right ((s.mem_regionSites b.patch i.val).mp i.property)]
  rw [H.mem_regionSites]
  exact i.val.property ▸ Iff.rfl

theorem nested_subsetBasisEquiv (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) :
    subsetBasisEquiv (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
      (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hc)
      (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
        (b.ball_subset_of_patch_subset c hc)) (b.nested_mem_iff c hc) = c.basisEquiv := by
  have hinv :
      (subsetBasisEquiv (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
        (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hc)
        (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
          (b.ball_subset_of_patch_subset c hc)) (b.nested_mem_iff c hc)).symm =
      c.basisEquiv.symm := by
    apply Equiv.ext
    intro ψ
    funext i
    exact (c.basisEquiv_symm_apply ψ i).symm
  exact congrArg Equiv.symm hinv

/-- Nested source-branch partial trace is exactly nested physical-ball
partial trace under the explicitly constructed tensor coordinates. -/
theorem nested_section_readout (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) (X : Operator (s.RegionBasis b.patch)) :
    c.toPhysical.toLinearMap ((s.restriction hc).toLinearMap X) =
      (H.restriction Metric.isBounded_ball Metric.isBounded_ball
        (b.ball_subset_of_patch_subset c hc)).toLinearMap (b.toPhysical.toLinearMap X) := by
  have hh := restriction_relabel (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
    (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hc)
    (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (b.ball_subset_of_patch_subset c hc)) (b.nested_mem_iff c hc) X
  rw [b.relabelBasis_occurrenceEquiv, b.nested_subsetBasisEquiv c hc] at hh
  exact hh.symm

theorem nested_section_readout_state (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) (ρ : s.RegionState b.patch) :
    c.toPhysical.mapState ((s.restriction hc).mapState ρ) =
      (H.restriction Metric.isBounded_ball Metric.isBounded_ball
        (b.ball_subset_of_patch_subset c hc)).mapState (b.toPhysical.mapState ρ) := by
  apply QState.ext
  exact b.nested_section_readout c hc ρ.val

theorem nested_section_readout_ancilla (b : BallSection s center q) (c : BallSection s d r)
    (hc : c.patch ⊆ b.patch) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × s.RegionBasis b.patch)) :
    (c.toPhysical.ancilla A).toLinearMap (((s.restriction hc).ancilla A).toLinearMap X) =
      ((H.restriction Metric.isBounded_ball Metric.isBounded_ball
        (b.ball_subset_of_patch_subset c hc)).ancilla A).toLinearMap
          ((b.toPhysical.ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨a',y⟩
  exact congrFun (congrFun (b.nested_section_readout c hc (bipartiteBlock X a a')) x) y

variable {U : Set E} {R : ℝ}

/-- The nested reference agrees with the smaller branch's original data
host by full-overlap consistency, even when the centers differ. -/
theorem nested_reference_readout (b : BallSection s center q) (c : BallSection s d r)
    (hcb : c.patch ⊆ b.patch) (data : BallDataOn H U R) (hq : q ≤ R) (hr : r ≤ R)
    (hc : Metric.ball center R ⊆ U) (hd : Metric.ball d R ⊆ U) :
    c.toPhysical.mapState ((s.restriction hcb).mapState (b.reference data hq hc)) =
      data.reference r hr d hd := by
  rw [b.nested_section_readout_state, b.toPhysical_reference]
  let hball := b.ball_subset_of_patch_subset c hcb
  calc
    _ = data.regionReference (Metric.ball d r) Metric.isBounded_ball center hc
        (hball.trans (Metric.ball_subset_ball hq)) :=
      data.regionReference_restrict Metric.isBounded_ball Metric.isBounded_ball hball
        center hc (Metric.ball_subset_ball hq)
    _ = data.regionReference (Metric.ball d r) Metric.isBounded_ball d hd
        (Metric.ball_subset_ball hr) :=
      data.regionReference_independent (Metric.ball d r) Metric.isBounded_ball center d hc hd
        (hball.trans (Metric.ball_subset_ball hq)) (Metric.ball_subset_ball hr)
    _ = _ := rfl

/-- The actual supplied ball reference is a positive witness satisfying
every admitted radius-`r` ball test contained in this source branch. -/
theorem reference_isConsistentOn (b : BallSection s center q) (data : BallDataOn H U R)
    (hq : q ≤ R) (hc : Metric.ball center R ⊆ U) (r : ℝ) (hr : r ≤ R) :
    IsConsistentOn s data b.patch r hr (b.reference data hq hc) := by
  apply (isConsistentOn_iff_reference_equations s data b.patch hr _).mpr
  intro test
  exact b.nested_reference_readout test.branch test.patch_subset data hq hr hc test.data_admitted

/-- Restricting that density supplies a consistent witness on any smaller
source host, with no further existence assumption. -/
theorem restricted_reference_isConsistentOn (b : BallSection s center q)
    (data : BallDataOn H U R) (hq : q ≤ R) (hc : Metric.ball center R ⊆ U)
    (r : ℝ) (hr : r ≤ R) {W : Set P} (hW : W ⊆ b.patch) :
    IsConsistentOn s data W r hr ((s.restriction hW).mapState (b.reference data hq hc)) :=
  IsConsistentOn.restrict s data (b.reference_isConsistentOn data hq hc r hr) hW

theorem exists_consistent_on_subset (b : BallSection s center q)
    (data : BallDataOn H U R) (hq : q ≤ R) (hc : Metric.ball center R ⊆ U)
    (r : ℝ) (hr : r ≤ R) {W : Set P} (hW : W ⊆ b.patch) :
    ∃ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ :=
  ⟨(s.restriction hW).mapState (b.reference data hq hc),
    b.restricted_reference_isConsistentOn data hq hc r hr hW⟩

/-- This specific visible density belongs to the information convex, with
the restriction of the ball reference as its explicit positive outer witness. -/
theorem restricted_reference_mem_informationConvexOn (b : BallSection s center q)
    (data : BallDataOn H U R) (hq : q ≤ R) (hc : Metric.ball center R ⊆ U)
    (r : ℝ) (hr : r ≤ R) {V W : Set P} (hVW : V ⊆ W) (hW : W ⊆ b.patch) :
    (s.restriction (hVW.trans hW)).mapState (b.reference data hq hc) ∈
      informationConvexOn s data V W hVW r hr := by
  refine ⟨(s.restriction hW).mapState (b.reference data hq hc),
    b.restricted_reference_isConsistentOn data hq hc r hr hW, ?_⟩
  exact s.restriction_trans hVW hW (b.reference data hq hc)

theorem informationConvexOn_nonempty (b : BallSection s center q) (data : BallDataOn H U R)
    (hq : q ≤ R) (hc : Metric.ball center R ⊆ U) (r : ℝ) (hr : r ≤ R)
    {V W : Set P} (hVW : V ⊆ W) (hW : W ⊆ b.patch) :
    (informationConvexOn s data V W hVW r hr).Nonempty :=
  ⟨_, b.restricted_reference_mem_informationConvexOn data hq hc r hr hVW hW⟩

end ExtendibilityPaper.ImmersedConstraints.BallSection

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.ball_subset_of_patch_subset,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_eq_inter_preimage,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_section_readout,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_section_readout_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_reference_readout,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_isConsistentOn,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.exists_consistent_on_subset,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.restricted_reference_mem_informationConvexOn,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.informationConvexOn_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
