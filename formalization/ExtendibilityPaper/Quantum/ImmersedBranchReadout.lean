import ExtendibilityPaper.Quantum.ImmersedBranchSites

/-!
# Physical restrictions on an immersed source branch

The source-occurrence partial traces agree with physical partial traces under
the branch's tensor-basis identification. All statements retain the full joint
operator, including arbitrary spectator systems. The branch reference therefore
has exactly the finite physical marginals of the admitted original data ball.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.BallSection

open FiniteSystem Matrix
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {center : E} {r : ℝ}

theorem pullSites_mem_iff (b : BallSection s center r) (t u : Finset H.Site)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (i : b.pullSites u) : i.val ∈ b.pullSites t ↔ (b.pullOccurrenceEquiv u hu i).val ∈ t := by
  rw [b.mem_pullSites]
  exact and_iff_right ((b.mem_pullSites u i.val).mp i.property).1

/-- The selected-coordinate equivalence uses exactly the same physical labels
as the equivalence constructed directly on the smaller branch region. -/
theorem subsetBasisEquiv_pull (b : BallSection s center r) (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u) :
    subsetBasisEquiv (b.pullOccurrenceEquiv u hu) (fun _ => Equiv.refl _)
      (b.pullSites_mono htu) htu (b.pullSites_mem_iff t u hu) = b.pullBasisEquiv t ht := by
  have hinv :
      (subsetBasisEquiv (b.pullOccurrenceEquiv u hu) (fun _ => Equiv.refl _)
        (b.pullSites_mono htu) htu (b.pullSites_mem_iff t u hu)).symm =
      (b.pullBasisEquiv t ht).symm := by
    ext x i
    rfl
  exact congrArg Equiv.symm hinv

/-- Physicalization commutes with genuine restriction within a branch. -/
theorem pullToPhysical_restriction (b : BallSection s center r) (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u)
    (X : Operator (Basis s.localBasis (b.pullSites u))) :
    (b.pullToPhysical t ht).toLinearMap
      ((restriction (H := s.localBasis) (b.pullSites_mono htu)).toLinearMap X) =
    (restriction (H := H.siteBasis) htu).toLinearMap
      ((b.pullToPhysical u hu).toLinearMap X) := by
  have hh := restriction_relabel (b.pullOccurrenceEquiv u hu) (fun _ => Equiv.refl _)
    (b.pullSites_mono htu) htu (b.pullSites_mem_iff t u hu) X
  rw [b.subsetBasisEquiv_pull t u ht hu htu] at hh
  exact hh.symm

theorem pullToPhysical_restriction_state (b : BallSection s center r) (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u)
    (ρ : QState (Basis s.localBasis (b.pullSites u))) :
    (b.pullToPhysical t ht).mapState
      (restrictState (H := s.localBasis) (b.pullSites_mono htu) ρ) =
    restrictState (H := H.siteBasis) htu ((b.pullToPhysical u hu).mapState ρ) := by
  apply QState.ext
  exact b.pullToPhysical_restriction t u ht hu htu ρ.val

theorem ancilla_pullToPhysical_restriction (b : BallSection s center r) (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u)
    (D : Type*) [Fintype D] [DecidableEq D]
    (X : Operator (D × Basis s.localBasis (b.pullSites u))) :
    ((b.pullToPhysical t ht).ancilla D).toLinearMap
      (((restriction (H := s.localBasis) (b.pullSites_mono htu)).ancilla D).toLinearMap X) =
    ((restriction (H := H.siteBasis) htu).ancilla D).toLinearMap
      (((b.pullToPhysical u hu).ancilla D).toLinearMap X) := by
  ext ⟨d,x⟩ ⟨d',y⟩
  exact congrFun (congrFun (b.pullToPhysical_restriction t u ht hu htu
    (bipartiteBlock X d d')) x) y

theorem ancilla_pullToPhysical_restriction_state (b : BallSection s center r)
    (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u)
    (D : Type*) [Fintype D] [DecidableEq D]
    (ρ : QState (D × Basis s.localBasis (b.pullSites u))) :
    ((b.pullToPhysical t ht).ancilla D).mapState
      (((restriction (H := s.localBasis) (b.pullSites_mono htu)).ancilla D).mapState ρ) =
    ((restriction (H := H.siteBasis) htu).ancilla D).mapState
      (((b.pullToPhysical u hu).ancilla D).mapState ρ) := by
  apply QState.ext
  exact b.ancilla_pullToPhysical_restriction t u ht hu htu D ρ.val

/-- Agreement with the original full-branch coordinate convention. -/
theorem relabelBasis_occurrenceEquiv (b : BallSection s center r) :
    relabelBasis (H := s.localBasis) (H' := H.siteBasis)
      b.occurrenceEquiv (fun _ => Equiv.refl _) = b.basisEquiv := by
  apply Equiv.ext
  intro x
  funext j
  obtain ⟨i, rfl⟩ := b.occurrenceEquiv.surjective j
  calc
    _ = x i := Equiv.piCongr_apply_apply (W := fun i : s.regionSites b.patch => s.localBasis i.val)
      (Z := fun j : H.regionSites (Metric.ball center r) Metric.isBounded_ball => H.siteBasis j.val)
      b.occurrenceEquiv (fun _ => Equiv.refl _) x i
    _ = _ := by
      change x i = x (b.occurrenceEquiv.symm (b.occurrenceEquiv i))
      congr 1
      exact (b.occurrenceEquiv.symm_apply_apply i).symm

theorem branch_mem_iff (b : BallSection s center r) (t : Finset H.Site)
    (i : s.regionSites b.patch) :
    i.val ∈ b.pullSites t ↔ (b.occurrenceEquiv i).val ∈ t := by
  rw [b.mem_pullSites]
  exact and_iff_right ((s.mem_regionSites b.patch i.val).mp i.property)

theorem subsetBasisEquiv_branch (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    subsetBasisEquiv b.occurrenceEquiv (fun _ => Equiv.refl _)
      (b.pullSites_subset t) ht (b.branch_mem_iff t) = b.pullBasisEquiv t ht := by
  have hinv :
      (subsetBasisEquiv b.occurrenceEquiv (fun _ => Equiv.refl _)
        (b.pullSites_subset t) ht (b.branch_mem_iff t)).symm =
      (b.pullBasisEquiv t ht).symm := by
    ext x i
    rfl
  exact congrArg Equiv.symm hinv

/-- Restriction from the entire branch agrees with physical restriction. -/
theorem pullToPhysical_branch_restriction (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (X : Operator (s.RegionBasis b.patch)) :
    (b.pullToPhysical t ht).toLinearMap
      ((restriction (H := s.localBasis) (b.pullSites_subset t)).toLinearMap X) =
    (restriction (H := H.siteBasis) ht).toLinearMap (b.toPhysical.toLinearMap X) := by
  have hh := restriction_relabel b.occurrenceEquiv (fun _ => Equiv.refl _)
    (b.pullSites_subset t) ht (b.branch_mem_iff t) X
  rw [b.subsetBasisEquiv_branch t ht, b.relabelBasis_occurrenceEquiv] at hh
  exact hh.symm

theorem pullToPhysical_branch_restriction_state (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (ρ : s.RegionState b.patch) :
    (b.pullToPhysical t ht).mapState
      (restrictState (H := s.localBasis) (b.pullSites_subset t) ρ) =
    restrictState (H := H.siteBasis) ht (b.toPhysical.mapState ρ) := by
  apply QState.ext
  exact b.pullToPhysical_branch_restriction t ht ρ.val

theorem ancilla_pullToPhysical_branch_restriction (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (D : Type*) [Fintype D] [DecidableEq D]
    (X : Operator (D × s.RegionBasis b.patch)) :
    ((b.pullToPhysical t ht).ancilla D).toLinearMap
      (((restriction (H := s.localBasis) (b.pullSites_subset t)).ancilla D).toLinearMap X) =
    ((restriction (H := H.siteBasis) ht).ancilla D).toLinearMap
      ((b.toPhysical.ancilla D).toLinearMap X) := by
  ext ⟨d,x⟩ ⟨d',y⟩
  exact congrFun (congrFun (b.pullToPhysical_branch_restriction t ht
    (bipartiteBlock X d d')) x) y

theorem ancilla_pullToPhysical_branch_restriction_state (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (D : Type*) [Fintype D] [DecidableEq D]
    (ρ : QState (D × s.RegionBasis b.patch)) :
    ((b.pullToPhysical t ht).ancilla D).mapState
      (((restriction (H := s.localBasis) (b.pullSites_subset t)).ancilla D).mapState ρ) =
    ((restriction (H := H.siteBasis) ht).ancilla D).mapState
      ((b.toPhysical.ancilla D).mapState ρ) := by
  apply QState.ext
  exact b.ancilla_pullToPhysical_branch_restriction t ht D ρ.val

variable {U : Set E} {R : ℝ}

/-- The raw branch reference has the original ball data's exact finite marginal. -/
theorem pullToPhysical_reference (b : BallSection s center r) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (data : BallDataOn H U R) (hr : r ≤ R) (hc : Metric.ball center R ⊆ U) :
    (b.pullToPhysical t ht).mapState
      (restrictState (H := s.localBasis) (b.pullSites_subset t) (b.reference data hr hc)) =
    data.finiteMarginal t center hc (ht.trans (H.regionSites_mono Metric.isBounded_ball
      Metric.isBounded_ball (Metric.ball_subset_ball hr))) := by
  rw [b.pullToPhysical_branch_restriction_state, b.toPhysical_reference]
  apply QState.ext
  exact restriction_comp (H := H.siteBasis)
    (s := H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (t := H.regionSites (Metric.ball center r) Metric.isBounded_ball) (u := t)
    (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hr)) ht (data.state center hc).val

theorem reference_restriction_eq_pullFromPhysical (b : BallSection s center r)
    (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (data : BallDataOn H U R) (hr : r ≤ R) (hc : Metric.ball center R ⊆ U) :
    restrictState (H := s.localBasis) (b.pullSites_subset t) (b.reference data hr hc) =
      (b.pullFromPhysical t ht).mapState (data.finiteMarginal t center hc
        (ht.trans (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
          (Metric.ball_subset_ball hr)))) := by
  rw [← b.pullToPhysical_reference t ht data hr hc, b.pullFromPhysical_pullToPhysical]

end ExtendibilityPaper.ImmersedConstraints.BallSection

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.ancilla_pullToPhysical_restriction_state,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_branch_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.ancilla_pullToPhysical_branch_restriction_state,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_reference,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restriction_eq_pullFromPhysical] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
