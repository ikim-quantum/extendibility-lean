import ExtendibilityPaper.Quantum.ImmersedLocalWitness
import ExtendibilityPaper.Quantum.ImmersedBranchRecovery

/-!
# Agreement of branch references on a common finite occurrence patch

Only finite occurrence containment is required. Two complete source branches
need not contain one another. On their common factors, physical labels induce
the same tensor-coordinate map, and full-overlap consistency identifies the
finite physical marginals of their admitted original data balls.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints
open FiniteSystem
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {center d : E} {q r : ℝ}

namespace BallSection

/-- The physical labels of a finite occurrence region. Distinct source
sheets are not collapsed until injectivity on a single branch is established. -/
def finiteLabels (T : Finset s.Occurrence) : Finset H.Site := T.image (fun i => i.val.1)

omit [ProperSpace E] in
theorem label_injective_on_branch (b : BallSection s center q) :
    Set.InjOn (fun i : s.Occurrence => i.val.1) (s.regionSites b.patch : Set s.Occurrence) := by
  intro i hi j hj hij
  apply Subtype.ext
  apply Prod.ext hij
  apply b.map_injective_on_patch
    ((s.mem_regionSites b.patch i).mp hi) ((s.mem_regionSites b.patch j).mp hj)
  exact i.property.trans ((congrArg H.position hij).trans j.property.symm)

/-- On a single branch, a finite occurrence patch has exactly one factor
for each of its physical labels. -/
def finiteOccurrenceEquiv (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) : T ≃ finiteLabels T :=
  Equiv.ofBijective
    (fun i => (⟨i.val.val.1, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩ : finiteLabels T))
    ⟨fun i j hij => Subtype.ext
      (b.label_injective_on_branch (hT i.property) (hT j.property) (congrArg Subtype.val hij)), by
      intro j
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩

def finiteBasisEquiv (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) : Basis s.localBasis T ≃ Basis H.siteBasis (finiteLabels T) :=
  relabelBasis (b.finiteOccurrenceEquiv T hT) (fun _ => Equiv.refl _)

/-- This coordinate map depends only on the occurrence patch, not on which
embedded branch establishes injectivity of its labels. -/
theorem finiteBasisEquiv_eq (b : BallSection s center q) (c : BallSection s d r)
    (T : Finset s.Occurrence) (hTb : T ⊆ s.regionSites b.patch)
    (hTc : T ⊆ s.regionSites c.patch) :
    b.finiteBasisEquiv T hTb = c.finiteBasisEquiv T hTc := by
  have hh : (b.finiteBasisEquiv T hTb).symm = (c.finiteBasisEquiv T hTc).symm := by
    apply Equiv.ext
    intro ψ
    funext i
    rfl
  exact congrArg Equiv.symm hh

theorem finiteLabels_subset (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) :
    finiteLabels T ⊆ H.regionSites (Metric.ball center q) Metric.isBounded_ball := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  apply (H.mem_regionSites _ _ _).mpr
  exact i.property ▸ b.map_mem_ball ((s.mem_regionSites b.patch i).mp (hT hi))

theorem finite_mem_iff (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) (i : s.regionSites b.patch) :
    i.val ∈ T ↔ (b.occurrenceEquiv i).val ∈ finiteLabels T := by
  constructor
  · intro hi
    exact Finset.mem_image.mpr ⟨i.val, hi, rfl⟩
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    have hh : j = i.val := b.label_injective_on_branch (hT hj) i.property hji
    exact hh ▸ hj

theorem finiteSubsetBasisEquiv (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) :
    subsetBasisEquiv (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
      (fun _ => Equiv.refl _) hT (b.finiteLabels_subset T hT) (b.finite_mem_iff T hT) =
        b.finiteBasisEquiv T hT := by
  have hh :
      (subsetBasisEquiv (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
        (fun _ => Equiv.refl _) hT (b.finiteLabels_subset T hT) (b.finite_mem_iff T hT)).symm =
      (b.finiteBasisEquiv T hT).symm := by
    apply Equiv.ext
    intro ψ
    funext i
    rfl
  exact congrArg Equiv.symm hh

/-- An arbitrary finite subpatch, which need not itself be a complete ball
branch, is read out by the actual physical-label partial trace. -/
theorem finite_readout (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) (X : Operator (s.RegionBasis b.patch)) :
    (QChannel.reindex (b.finiteBasisEquiv T hT)).toLinearMap
      ((restriction (H := s.localBasis) hT).toLinearMap X) =
    (restriction (H := H.siteBasis) (b.finiteLabels_subset T hT)).toLinearMap
      (b.toPhysical.toLinearMap X) := by
  have hh := restriction_relabel (H := s.localBasis) (H' := H.siteBasis) b.occurrenceEquiv
    (fun _ => Equiv.refl _) hT (b.finiteLabels_subset T hT) (b.finite_mem_iff T hT) X
  rw [b.relabelBasis_occurrenceEquiv, b.finiteSubsetBasisEquiv T hT] at hh
  exact hh.symm

theorem finite_readout_state (b : BallSection s center q) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) (ρ : s.RegionState b.patch) :
    (QChannel.reindex (b.finiteBasisEquiv T hT)).mapState
      (restrictState (H := s.localBasis) hT ρ) =
    restrictState (H := H.siteBasis) (b.finiteLabels_subset T hT) (b.toPhysical.mapState ρ) := by
  apply QState.ext
  exact b.finite_readout T hT ρ.val

variable {U : Set E} {R : ℝ}

/-- The finite readout is the exact supplied marginal on its physical labels. -/
theorem reference_finite_readout (b : BallSection s center q) (data : BallDataOn H U R)
    (hq : q ≤ R) (hc : Metric.ball center R ⊆ U) (T : Finset s.Occurrence)
    (hT : T ⊆ s.regionSites b.patch) :
    (QChannel.reindex (b.finiteBasisEquiv T hT)).mapState
      (restrictState (H := s.localBasis) hT (b.reference data hq hc)) =
    data.finiteMarginal (finiteLabels T) center hc
      ((b.finiteLabels_subset T hT).trans
        (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
          (Metric.ball_subset_ball hq))) := by
  rw [b.finite_readout_state, b.toPhysical_reference]
  apply QState.ext
  exact restriction_comp (H := H.siteBasis)
    (s := H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (t := H.regionSites (Metric.ball center q) Metric.isBounded_ball) (u := finiteLabels T)
    (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hq)) (b.finiteLabels_subset T hT) (data.state center hc).val

set_option maxHeartbeats 800000 in
/-- References on any two admitted branches agree on every finite patch of
the same source occurrences. No geometric branch containment is required. -/
theorem reference_restrict_common (b : BallSection s center q) (c : BallSection s d r)
    (data : BallDataOn H U R) (hq : q ≤ R) (hr : r ≤ R)
    (hb : Metric.ball center R ⊆ U) (hc : Metric.ball d R ⊆ U)
    (T : Finset s.Occurrence) (hTb : T ⊆ s.regionSites b.patch)
    (hTc : T ⊆ s.regionSites c.patch) :
    restrictState (H := s.localBasis) hTb (b.reference data hq hb) =
      restrictState (H := s.localBasis) hTc (c.reference data hr hc) := by
  have hleft := b.reference_finite_readout data hq hb T hTb
  have hright := c.reference_finite_readout data hr hc T hTc
  rw [← b.finiteBasisEquiv_eq c T hTb hTc] at hright
  have hmid := data.finiteMarginal_independent (finiteLabels T) center d hb hc
    ((b.finiteLabels_subset T hTb).trans
      (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball (Metric.ball_subset_ball hq)))
    ((c.finiteLabels_subset T hTc).trans
      (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball (Metric.ball_subset_ball hr)))
  apply QState.ext
  apply reindex_injective (b.finiteBasisEquiv T hTb)
  exact congrArg QState.val (hleft.trans (hmid.trans hright.symm))

/-- Even a complete tested branch reference is obtained from the enclosing
reference if just its occupied occurrences are contained there. -/
theorem reference_restrict_of_sites_subset (b : BallSection s center q) (c : BallSection s d r)
    (data : BallDataOn H U R) (hq : q ≤ R) (hr : r ≤ R)
    (hb : Metric.ball center R ⊆ U) (hc : Metric.ball d R ⊆ U)
    (hsites : s.regionSites c.patch ⊆ s.regionSites b.patch) :
    restrictState (H := s.localBasis) hsites (b.reference data hq hb) = c.reference data hr hc := by
  exact (b.reference_restrict_common c data hq hr hb hc (s.regionSites c.patch)
    hsites (Finset.Subset.refl _)).trans (restrictState_self _)

end BallSection

namespace ConfigurationFamily
open FiniteLocalAxioms
variable {U : Set E} {R : ℝ} {W : Set P} {data : BallDataOn H U R}
variable {Λ : Set (Configuration H.Site)} {ι : Type*}

/-- A reference branch enclosing the actual finite occurrence support gives
the microscopic family's exact reference, even without geometric containment
of the entire microscopic query branch. -/
theorem reference_eq_restrict_branch (F : ConfigurationFamily s data W r Λ ι)
    (hr : r ≤ R) (i : ι) (b : BallSection s center q) (hq : q ≤ R)
    (hb : Metric.ball center R ⊆ U) (hpatch : F.patch i ⊆ s.regionSites b.patch) :
    restrictState (H := s.localBasis) hpatch (b.reference data hq hb) = F.reference hr i :=
  b.reference_restrict_common (F.query i).branch data hq hr hb (F.query i).data_admitted
    (F.patch i) hpatch (F.patch_subset_branch i)

end ConfigurationFamily
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteOccurrenceEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteBasisEquiv_eq,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.finite_readout,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_finite_readout,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrict_common,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrict_of_sites_subset,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_eq_restrict_branch] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
