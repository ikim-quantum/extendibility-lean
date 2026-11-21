import ExtendibilityPaper.Quantum.ImmersedSourceSections
import ExtendibilityPaper.Quantum.ImmersedConstraints

/-!
# Source embeddings preserve every local consistency test

An embedding preserving physical positions transports all ball sections in
both directions. The tensor relabeling commutes with their actual partial
traces and physical reference coordinates. Consequently the information
convex on the exact image is isomorphic by inverse CPTP channels.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open FiniteSystem Matrix
universe u v w w'
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)
variable {center : E} {r : ℝ}

private theorem ballBasis_apply (b : BallSection s center r)
    (ψ : s.RegionBasis b.patch) (i : s.regionSites b.patch) :
    b.basisEquiv ψ (b.occurrenceEquiv i) = ψ i := by
  change ψ (b.occurrenceEquiv.symm (b.occurrenceEquiv i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ (b.occurrenceEquiv.symm_apply_apply i))

private theorem ballBasis_symm_apply (b : BallSection s center r)
    (ψ : H.RegionBasis (Metric.ball center r) Metric.isBounded_ball)
    (i : s.regionSites b.patch) :
    b.basisEquiv.symm ψ i = ψ (b.occurrenceEquiv i) := by
  have hh := congrFun (b.basisEquiv.apply_symm_apply ψ) (b.occurrenceEquiv i)
  rw [ballBasis_apply] at hh
  exact hh

omit [ProperSpace E] in
theorem section_mem_iff (b : BallSection s center r) (c : BallSection t center r)
    (hpatch : c.patch = e.map '' b.patch) (W : Set P) (i : s.regionSites W) :
    i.val ∈ s.regionSites b.patch ↔
      ((e.occurrenceEquiv W) i).val ∈ t.regionSites c.patch := by
  simp only [Source.mem_regionSites]
  change i.val.val.2 ∈ b.patch ↔ e.map i.val.val.2 ∈ c.patch
  rw [hpatch]
  exact e.injective.mem_set_image.symm

private theorem sectionSubset_symm_physical (b : BallSection s center r)
    (c : BallSection t center r) (hpatch : c.patch = e.map '' b.patch)
    {W : Set P} (hb : b.patch ⊆ W) (hc : c.patch ⊆ e.map '' W)
    (ψ : H.RegionBasis (Metric.ball center r) Metric.isBounded_ball) :
    (subsetBasisEquiv (H := s.localBasis) (H' := t.localBasis) (e.occurrenceEquiv W)
      (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hb)
      (t.regionSites_mono hc) (e.section_mem_iff b c hpatch W)).symm
        (c.basisEquiv.symm ψ) = b.basisEquiv.symm ψ := by
  funext i
  change (c.basisEquiv.symm ψ)
    ((subsetSiteEquiv (e.occurrenceEquiv W) (s.regionSites_mono hb)
      (t.regionSites_mono hc) (e.section_mem_iff b c hpatch W)) i) =
    (b.basisEquiv.symm ψ) i
  rw [ballBasis_symm_apply, ballBasis_symm_apply]
  rfl

/-- The complete physical readout of a transported branch commutes with
the source-coordinate change. This is an identity on arbitrary operators. -/
theorem section_readout_toTarget (b : BallSection s center r) (c : BallSection t center r)
    (hpatch : c.patch = e.map '' b.patch) {W : Set P}
    (hb : b.patch ⊆ W) (hc : c.patch ⊆ e.map '' W)
    (X : Operator (s.RegionBasis W)) :
    c.toPhysical.toLinearMap
      ((t.restriction hc).toLinearMap ((e.toTarget W).toLinearMap X)) =
    b.toPhysical.toLinearMap ((s.restriction hb).toLinearMap X) := by
  let esub := subsetBasisEquiv (H := s.localBasis) (H' := t.localBasis)
    (e.occurrenceEquiv W) (fun i => Equiv.refl (s.localBasis i.val))
    (s.regionSites_mono hb) (t.regionSites_mono hc) (e.section_mem_iff b c hpatch W)
  have hn : (t.restriction hc).toLinearMap ((e.toTarget W).toLinearMap X) =
      (QChannel.reindex esub).toLinearMap ((s.restriction hb).toLinearMap X) := by
    have hh := restriction_relabel (H := s.localBasis) (H' := t.localBasis)
      (e.occurrenceEquiv W) (fun i => Equiv.refl (s.localBasis i.val))
      (s.regionSites_mono hb) (t.regionSites_mono hc)
      (e.section_mem_iff b c hpatch W) X
    rw [← e.basisEquiv_eq_relabelBasis W] at hh
    exact hh
  calc
    _ = c.toPhysical.toLinearMap
        ((QChannel.reindex esub).toLinearMap ((s.restriction hb).toLinearMap X)) :=
      congrArg c.toPhysical.toLinearMap hn
    _ = _ := by
      ext x y
      exact congrArg₂ ((s.restriction hb).toLinearMap X)
        (e.sectionSubset_symm_physical b c hpatch hb hc x)
        (e.sectionSubset_symm_physical b c hpatch hb hc y)

theorem section_readout_toTarget_state (b : BallSection s center r)
    (c : BallSection t center r) (hpatch : c.patch = e.map '' b.patch) {W : Set P}
    (hb : b.patch ⊆ W) (hc : c.patch ⊆ e.map '' W) (ρ : s.RegionState W) :
    c.toPhysical.mapState ((t.restriction hc).mapState ((e.toTarget W).mapState ρ)) =
    b.toPhysical.mapState ((s.restriction hb).mapState ρ) := by
  apply QState.ext
  exact e.section_readout_toTarget b c hpatch hb hc ρ.val

/-- The physical readout identity includes all correlations with a spectator. -/
theorem section_readout_toTarget_ancilla (b : BallSection s center r)
    (c : BallSection t center r) (hpatch : c.patch = e.map '' b.patch) {W : Set P}
    (hb : b.patch ⊆ W) (hc : c.patch ⊆ e.map '' W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × s.RegionBasis W)) :
    (c.toPhysical.ancilla A).toLinearMap
      (((t.restriction hc).ancilla A).toLinearMap (((e.toTarget W).ancilla A).toLinearMap X)) =
    (b.toPhysical.ancilla A).toLinearMap (((s.restriction hb).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨a',y⟩
  exact congrFun (congrFun (e.section_readout_toTarget b c hpatch hb hc
    (bipartiteBlock X a a')) x) y

variable {U : Set E} {R : ℝ}

/-- Actual branch reference densities agree under the occurrence reindexing.
The identity restriction in the target resolves the equal image-region types. -/
theorem section_reference_toTarget (b : BallSection s center r) (c : BallSection t center r)
    (hpatch : c.patch = e.map '' b.patch) (data : BallDataOn H U R)
    (hr : r ≤ R) (hc : Metric.ball center R ⊆ U) :
    (t.restriction hpatch.subset).mapState
      ((e.toTarget b.patch).mapState (b.reference data hr hc)) = c.reference data hr hc := by
  have hh := e.section_readout_toTarget_state b c hpatch (Set.Subset.refl b.patch)
    hpatch.subset (b.reference data hr hc)
  have hs : (s.restriction (Set.Subset.refl b.patch)).mapState (b.reference data hr hc) =
      b.reference data hr hc := by
    apply QState.ext
    exact restriction_self (b.reference data hr hc).val
  rw [hs, b.toPhysical_reference] at hh
  have hh' := congrArg c.fromPhysical.mapState hh
  rw [c.fromPhysical_toPhysical] at hh'
  exact hh'

/-- Every admitted ball-section constraint is preserved and reflected. The
embedding need not be globally open, and the physical immersion may overlap. -/
theorem isConsistentOn_toTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (W : Set P) (hr : r ≤ R) (ρ : s.RegionState W) :
    IsConsistentOn s data W r hr ρ ↔
      IsConsistentOn t data (e.map '' W) r hr ((e.toTarget W).mapState ρ) := by
  constructor
  · intro hρ
    apply (isConsistentOn_iff_reference_equations t data _ hr _).mpr
    intro q
    let b := e.liftSection he q.branch (q.patch_subset.trans (Set.image_subset_range _ _))
    have hb : b.patch ⊆ W := e.liftSection_patch_subset he q.branch q.patch_subset
    have hp : q.branch.patch = e.map '' b.patch :=
      (e.liftSection_patch_image he q.branch _).symm
    rw [e.section_readout_toTarget_state b q.branch hp hb q.patch_subset]
    exact hρ.reference_equation s data ⟨q.center, b, hb, q.data_admitted⟩
  · intro hρ
    apply (isConsistentOn_iff_reference_equations s data _ hr _).mpr
    intro q
    let c := e.mapSection he.continuous q.branch
    have hp : c.patch = e.map '' q.branch.patch := e.mapSection_patch he.continuous q.branch
    have hc : c.patch ⊆ e.map '' W := hp.subset.trans (Set.image_mono q.patch_subset)
    have hh := hρ.reference_equation t data ⟨q.center, c, hc, q.data_admitted⟩
    rw [e.section_readout_toTarget_state q.branch c hp q.patch_subset hc] at hh
    exact hh

theorem isConsistentOn_fromTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (W : Set P) (hr : r ≤ R)
    (ρ : t.RegionState (e.map '' W)) :
    IsConsistentOn t data (e.map '' W) r hr ρ ↔
      IsConsistentOn s data W r hr ((e.fromTarget W).mapState ρ) := by
  have hh := e.isConsistentOn_toTarget_iff he data W hr ((e.fromTarget W).mapState ρ)
  rw [e.toTarget_fromTarget_state] at hh
  exact hh.symm

/-- A visible state has a consistent positive outer witness exactly when its
source-coordinate image does; the outer witness is transported explicitly. -/
theorem informationConvexOn_toTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (ρ : s.RegionState V) :
    ρ ∈ informationConvexOn s data V W hVW r hr ↔
      (e.toTarget V).mapState ρ ∈ informationConvexOn t data
        (e.map '' V) (e.map '' W) (Set.image_mono hVW) r hr := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨(e.toTarget W).mapState σ, (e.isConsistentOn_toTarget_iff he data W hr σ).mp hσ, ?_⟩
    exact e.restriction_toTarget_state hVW σ
  · rintro ⟨σ, hσ, hread⟩
    refine ⟨(e.fromTarget W).mapState σ,
      (e.isConsistentOn_fromTarget_iff he data W hr σ).mp hσ, ?_⟩
    exact (e.restriction_fromTarget_state hVW σ).trans
      ((congrArg (e.fromTarget V).mapState hread).trans (e.fromTarget_toTarget_state V ρ))

theorem informationConvexOn_fromTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (ρ : t.RegionState (e.map '' V)) :
    ρ ∈ informationConvexOn t data (e.map '' V) (e.map '' W) (Set.image_mono hVW) r hr ↔
      (e.fromTarget V).mapState ρ ∈ informationConvexOn s data V W hVW r hr := by
  have hh := e.informationConvexOn_toTarget_iff he data V W hVW hr ((e.fromTarget V).mapState ρ)
  rw [e.toTarget_fromTarget_state] at hh
  exact hh.symm

/-- Inverse CPTP channels give the information-convex isomorphism on the
exact source image. No extra witness or reference compatibility is assumed. -/
def informationConvexOn_channelIso (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R) :
    ChannelIso (informationConvexOn s data V W hVW r hr)
      (informationConvexOn t data (e.map '' V) (e.map '' W) (Set.image_mono hVW) r hr) where
  forward := e.toTarget V
  backward := e.fromTarget V
  forward_mem ρ hρ := (e.informationConvexOn_toTarget_iff he data V W hVW hr ρ).mp hρ
  backward_mem ρ hρ := (e.informationConvexOn_fromTarget_iff he data V W hVW hr ρ).mp hρ
  backward_forward ρ _ := e.fromTarget_toTarget_state V ρ
  forward_backward ρ _ := e.toTarget_fromTarget_state V ρ

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_readout_toTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_readout_toTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_reference_toTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.isConsistentOn_toTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.isConsistentOn_fromTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_toTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_channelIso] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
