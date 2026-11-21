import ExtendibilityPaper.Quantum.ImmersedConstraints
import ExtendibilityPaper.Quantum.FiniteSystemTensor

/-!
# Gluing along a seam at the level of the immersed source

Manuscript reference: `thm:boundary_gluing` (`main.tex`),
whose proof needs consistency of the glued state on the glued region.
Mathlib has no pushout of manifolds with boundary, so gluing is performed inside a
common ambient compact source `s : Source H P`: the regions `M`, `M'` are subsets of
`P` (their union being the glued region and their intersection the seam collar), and
the sources for `M`, `M'`, `M ∩ M'` are the restrictions of `s` (`s.regionSites`).
No quotient space is formed, so the `Fintype`/`DecidableEq` occurrence instances of
`s` are used unchanged.

* Site sets: `sites(M ∪ M') = sites M ∪ sites M'`, `sites(M ∩ M') = sites M ∩ sites M'`,
  and `sites(M ∪ M')` is the disjoint union of the sites of `M \ M'`, `M ∩ M'`, `M' \ M`.
* Finite-system factorization (`glueSplit`): a state on `M ∪ M'` is a state on
  `(M \ M') × (M ∩ M') × (M' \ M)`; the marginals on `M` and `M'` are partial traces of it.
* `isConsistentOn_union_iff`: if every admitted ball section of the union lies in `M` or
  in `M'`, consistency on `M ∪ M'` is equivalent to consistency of both restrictions.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w

open ExtendibilityPaper.FiniteSystem

/-! ### Generic finite-system cast and split -/

section Generic

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Transport a configuration along an equality of site sets. -/
def basisCast {S T : Finset Ω} (h : S = T) : Basis H S ≃ Basis H T where
  toFun x i := x ⟨i.1, h ▸ i.2⟩
  invFun x i := x ⟨i.1, h ▸ i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor splitting of a site set known to be a disjoint union. -/
def castSplit {S T U : Finset Ω} (h : S = T ∪ U) (hd : Disjoint T U) :
    Basis H S ≃ Basis H T × Basis H U :=
  (basisCast h).trans (unionSplit hd)

theorem restrictState_castSplit_left {S T U : Finset Ω} (h : S = T ∪ U)
    (hd : Disjoint T U) (hT : T ⊆ S) (ρ : QState (Basis H S)) :
    restrictState hT ρ =
      (QChannel.traceRight (Basis H T) (Basis H U)).mapState
        ((QChannel.reindex (castSplit (H := H) h hd)).mapState ρ) := by
  subst h
  exact restrictState_union_left hd ρ

theorem restrictState_castSplit_right {S T U : Finset Ω} (h : S = T ∪ U)
    (hd : Disjoint T U) (hU : U ⊆ S) (ρ : QState (Basis H S)) :
    restrictState hU ρ =
      (QChannel.traceLeft (Basis H T) (Basis H U)).mapState
        ((QChannel.reindex (castSplit (H := H) h hd)).mapState ρ) := by
  subst h
  exact restrictState_union_right hd ρ

end Generic

namespace Source

variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) (M M' : Set P)

/-- The glued region's occurrence sites are the union of the two parts' sites. -/
theorem regionSites_glue : s.regionSites (M ∪ M') = s.regionSites M ∪ s.regionSites M' :=
  s.regionSites_union M M'

/-- The seam collar's occurrence sites are the common sites. -/
theorem regionSites_seam : s.regionSites (M ∩ M') = s.regionSites M ∩ s.regionSites M' :=
  s.regionSites_inter M M'

theorem disjoint_regionSites_sdiff_left :
    Disjoint (s.regionSites (M \ M')) (s.regionSites M') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [mem_regionSites, Set.mem_sdiff] at hp hp'
  exact hp.2 hp'

theorem disjoint_regionSites_sdiff_right :
    Disjoint (s.regionSites M) (s.regionSites (M' \ M)) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [mem_regionSites, Set.mem_sdiff] at hp hp'
  exact hp'.2 hp

theorem disjoint_regionSites_sdiff_inter :
    Disjoint (s.regionSites (M \ M')) (s.regionSites (M ∩ M')) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [mem_regionSites, Set.mem_sdiff, Set.mem_inter_iff] at hp hp'
  exact hp.2 hp'.2

/-- `sites(M ∪ M') = sites M ∪ sites(M' \ M)`, a disjoint union. -/
theorem regionSites_glue_eq_right :
    s.regionSites (M ∪ M') = s.regionSites M ∪ s.regionSites (M' \ M) := by
  ext p; simp only [Finset.mem_union, mem_regionSites, Set.mem_union, Set.mem_sdiff]; tauto

/-- `sites(M ∪ M') = sites(M \ M') ∪ sites M'`, a disjoint union. -/
theorem regionSites_glue_eq_left :
    s.regionSites (M ∪ M') = s.regionSites (M \ M') ∪ s.regionSites M' := by
  ext p; simp only [Finset.mem_union, mem_regionSites, Set.mem_union, Set.mem_sdiff]; tauto

/-- `sites M = sites(M \ M') ∪ sites(M ∩ M')`. -/
theorem regionSites_eq_sdiff_union_inter :
    s.regionSites M = s.regionSites (M \ M') ∪ s.regionSites (M ∩ M') := by
  ext p; simp only [Finset.mem_union, mem_regionSites, Set.mem_sdiff, Set.mem_inter_iff]; tauto

/-- A state on the glued region is a state on
`(M \ M') × (M ∩ M') × (M' \ M)`, with the occurrence sites kept distinct. -/
def glueSplit : s.RegionBasis (M ∪ M') ≃
    s.RegionBasis (M \ M') × s.RegionBasis (M ∩ M') × s.RegionBasis (M' \ M) :=
  ((castSplit (H := s.localBasis) (s.regionSites_glue_eq_right M M')
      (s.disjoint_regionSites_sdiff_right M M')).trans
    (Equiv.prodCongr
      (castSplit (H := s.localBasis) (s.regionSites_eq_sdiff_union_inter M M')
        (s.disjoint_regionSites_sdiff_inter M M')) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

/-- The marginal on `M` of a glued state is the partial trace of the outer factor
`M' \ M` (the first two factors of `glueSplit` are `M \ M'` and `M ∩ M'`, together `M`). -/
theorem restriction_glue_left (ρ : s.RegionState (M ∪ M')) :
    (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState ρ =
      (QChannel.traceRight (s.RegionBasis M) (s.RegionBasis (M' \ M))).mapState
        ((QChannel.reindex (castSplit (H := s.localBasis)
          (s.regionSites_glue_eq_right M M')
          (s.disjoint_regionSites_sdiff_right M M'))).mapState ρ) :=
  by
  have e : (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState ρ =
      restrictState (H := s.localBasis) (s.regionSites_mono (Set.subset_union_left : M ⊆ M ∪ M')) ρ := by
    simp only [Source.restriction, restrictState]
  rw [e]
  exact restrictState_castSplit_left (H := s.localBasis) (s.regionSites_glue_eq_right M M')
    (s.disjoint_regionSites_sdiff_right M M') (s.regionSites_mono (Set.subset_union_left : M ⊆ M ∪ M')) ρ

/-- The marginal on `M'` of a glued state is the partial trace of the factor `M \ M'`. -/
theorem restriction_glue_right (ρ : s.RegionState (M ∪ M')) :
    (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState ρ =
      (QChannel.traceLeft (s.RegionBasis (M \ M')) (s.RegionBasis M')).mapState
        ((QChannel.reindex (castSplit (H := s.localBasis)
          (s.regionSites_glue_eq_left M M')
          (s.disjoint_regionSites_sdiff_left M M'))).mapState ρ) :=
  by
  have e : (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState ρ =
      restrictState (H := s.localBasis) (s.regionSites_mono (Set.subset_union_right : M' ⊆ M ∪ M')) ρ := by
    simp only [Source.restriction, restrictState]
  rw [e]
  exact restrictState_castSplit_right (H := s.localBasis) (s.regionSites_glue_eq_left M M')
    (s.disjoint_regionSites_sdiff_left M M') (s.regionSites_mono (Set.subset_union_right : M' ⊆ M ∪ M')) ρ

/-- Two states on `M` and `M'` that agree on the seam `M ∩ M'` (as partial traces). -/
def SeamAgree (σ : s.RegionState M) (σ' : s.RegionState M') : Prop :=
  (s.restriction (Set.inter_subset_left : M ∩ M' ⊆ M)).mapState σ =
    (s.restriction (Set.inter_subset_right : M ∩ M' ⊆ M')).mapState σ'

/-- The restrictions of a glued state agree on the seam. -/
theorem seamAgree_restrictions (ρ : s.RegionState (M ∪ M')) :
    s.SeamAgree M M' ((s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState ρ)
      ((s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState ρ) := by
  unfold SeamAgree
  rw [s.restriction_trans, s.restriction_trans]

end Source

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ}

/-- Literal hypothesis: every admitted ball section (reference query) of the union
lies in `M` or in `M'`; geometric callers discharge it with collar widths. -/
def AdmittedBallsInOnePart (U : Set E) (R r : ℝ) (M M' : Set P) : Prop :=
  ∀ q : ReferenceQuery s U (M ∪ M') R r, q.branch.patch ⊆ M ∨ q.branch.patch ⊆ M'

/-- Consistency on a union is equivalent to consistency of both restrictions, provided
every admitted ball of the union lies in one part. -/
theorem isConsistentOn_union_iff (data : BallDataOn H U R) (M M' : Set P) (hr : r ≤ R)
    (hball : AdmittedBallsInOnePart s U R r M M') (ρ : s.RegionState (M ∪ M')) :
    IsConsistentOn s data (M ∪ M') r hr ρ ↔
      IsConsistentOn s data M r hr
          ((s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState ρ) ∧
        IsConsistentOn s data M' r hr
          ((s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState ρ) := by
  refine ⟨fun h => ⟨h.restrict s data _, h.restrict s data _⟩, ?_⟩
  rintro ⟨hM, hM'⟩ q
  rcases hball q with h | h
  · have hq := hM ⟨q.center, q.branch, h, q.data_admitted⟩
    change (s.restriction h).mapState ((s.restriction _).mapState ρ) = _ at hq
    rw [s.restriction_trans] at hq
    exact hq
  · have hq := hM' ⟨q.center, q.branch, h, q.data_admitted⟩
    change (s.restriction h).mapState ((s.restriction _).mapState ρ) = _ at hq
    rw [s.restriction_trans] at hq
    exact hq

/-- Forward direction needs no geometric hypothesis. -/
theorem IsConsistentOn.restrict_parts (data : BallDataOn H U R) {M M' : Set P} {hr : r ≤ R}
    {ρ : s.RegionState (M ∪ M')} (h : IsConsistentOn s data (M ∪ M') r hr ρ) :
    IsConsistentOn s data M r hr
        ((s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState ρ) ∧
      IsConsistentOn s data M' r hr
        ((s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState ρ) :=
  ⟨h.restrict s data _, h.restrict s data _⟩

/-- Gluing at the level of the information-convex readout: a glued consistent witness
on `W ⊇ M ∪ M'` yields consistent witnesses for both parts agreeing on the seam. -/
theorem exists_consistent_pair_of_glue (data : BallDataOn H U R) {M M' : Set P}
    (hr : r ≤ R) (ρ : s.RegionState (M ∪ M'))
    (h : IsConsistentOn s data (M ∪ M') r hr ρ) :
    ∃ σ : s.RegionState M, ∃ σ' : s.RegionState M',
      IsConsistentOn s data M r hr σ ∧ IsConsistentOn s data M' r hr σ' ∧
        s.SeamAgree M M' σ σ' :=
  ⟨_, _, h.restrict s data _, h.restrict s data _, s.seamAgree_restrictions M M' ρ⟩

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.Source.glueSplit,
      ``ExtendibilityPaper.ImmersedConstraints.Source.restriction_glue_left,
      ``ExtendibilityPaper.ImmersedConstraints.Source.restriction_glue_right,
      ``ExtendibilityPaper.ImmersedConstraints.Source.seamAgree_restrictions,
      ``ExtendibilityPaper.ImmersedConstraints.isConsistentOn_union_iff,
      ``ExtendibilityPaper.ImmersedConstraints.exists_consistent_pair_of_glue] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
