import ExtendibilityPaper.Quantum.ImmersedConstraintsBasic
import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.FiniteSystemRelabel

/-!
# Occurrence coordinates under an injective source inclusion

An injective inclusion of source labels preserving their physical positions
identifies exactly the occurrence factors in the image. Physical positions
themselves need not be injective. Literal partial traces commute with this
coordinate change, on all operators and with arbitrary external ancillas.
-/
noncomputable section
open scoped BigOperators
namespace ExtendibilityPaper.ImmersedConstraints
open FiniteSystem
universe u v w w'
variable {E : Type u} [MetricSpace E]
  {H : AmbientSpinSystem.{u,v} E}
  {P : Type w} [TopologicalSpace P] [CompactSpace P]
  {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]

/-- Source injectivity preserves tensor-factor multiplicity. No injectivity
of either physical immersion is imposed. -/
structure SourceEmbedding (s : Source H P) (t : Source H Q) where
  map : P → Q
  injective : Function.Injective map
  physical : ∀ x, t.map (map x) = s.map x

namespace SourceEmbedding
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)

def occurrenceMap (i : s.Occurrence) : t.Occurrence :=
  ⟨(i.val.1, e.map i.val.2), (e.physical i.val.2).trans i.property⟩

omit [CompactSpace P] [CompactSpace Q] in
@[simp] theorem occurrenceMap_label (i : s.Occurrence) :
    (e.occurrenceMap i).val.1 = i.val.1 := rfl

omit [CompactSpace P] [CompactSpace Q] in
@[simp] theorem occurrenceMap_source (i : s.Occurrence) :
    (e.occurrenceMap i).val.2 = e.map i.val.2 := rfl

omit [CompactSpace P] [CompactSpace Q] in
theorem occurrenceMap_injective : Function.Injective e.occurrenceMap := by
  intro i j hij
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : t.Occurrence ↦ z.val.1) hij)
    (e.injective (congrArg (fun z : t.Occurrence ↦ z.val.2) hij))

theorem occurrenceMap_mem_image_iff (V : Set P) (i : s.Occurrence) :
    e.occurrenceMap i ∈ t.regionSites (e.map '' V) ↔ i ∈ s.regionSites V := by
  simp only [Source.mem_regionSites, occurrenceMap_source]
  exact e.injective.mem_set_image

private def preimagePoint (V : Set P) (i : t.regionSites (e.map '' V)) : P :=
  ((t.mem_regionSites _ _).mp i.property).choose

omit [CompactSpace P] in
private theorem preimagePoint_mem (V : Set P) (i : t.regionSites (e.map '' V)) :
    e.preimagePoint V i ∈ V :=
  ((t.mem_regionSites _ _).mp i.property).choose_spec.1

omit [CompactSpace P] in
private theorem map_preimagePoint (V : Set P) (i : t.regionSites (e.map '' V)) :
    e.map (e.preimagePoint V i) = i.val.val.2 :=
  ((t.mem_regionSites _ _).mp i.property).choose_spec.2

def occurrenceEquiv (V : Set P) : s.regionSites V ≃ t.regionSites (e.map '' V) where
  toFun i := ⟨e.occurrenceMap i.val, (e.occurrenceMap_mem_image_iff V i.val).mpr i.property⟩
  invFun i := ⟨⟨(i.val.val.1, e.preimagePoint V i), by
    rw [← e.physical, e.map_preimagePoint]
    exact i.val.property⟩, (s.mem_regionSites _ _).mpr (e.preimagePoint_mem V i)⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact e.injective (e.map_preimagePoint V _)
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (e.map_preimagePoint V i)

@[simp] theorem occurrenceEquiv_label (V : Set P) (i : s.regionSites V) :
    (e.occurrenceEquiv V i).val.val.1 = i.val.val.1 := rfl

@[simp] theorem occurrenceEquiv_symm_label (V : Set P) (i : t.regionSites (e.map '' V)) :
    ((e.occurrenceEquiv V).symm i).val.val.1 = i.val.val.1 := rfl

/-- Only the source-occurrence coordinates change; each spin basis is fixed. -/
def basisEquiv (V : Set P) : s.RegionBasis V ≃ t.RegionBasis (e.map '' V) :=
  Equiv.piCongrLeft' (fun i : s.regionSites V ↦ s.localBasis i.val) (e.occurrenceEquiv V)

theorem basisEquiv_apply_occurrenceEquiv (V : Set P) (ψ : s.RegionBasis V)
    (i : s.regionSites V) : e.basisEquiv V ψ (e.occurrenceEquiv V i) = ψ i := by
  change ψ ((e.occurrenceEquiv V).symm (e.occurrenceEquiv V i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ ((e.occurrenceEquiv V).symm_apply_apply i))

theorem basisEquiv_symm_apply (V : Set P) (ψ : t.RegionBasis (e.map '' V))
    (i : s.regionSites V) : (e.basisEquiv V).symm ψ i = ψ (e.occurrenceEquiv V i) := by
  have h := congrFun ((e.basisEquiv V).apply_symm_apply ψ) (e.occurrenceEquiv V i)
  rw [e.basisEquiv_apply_occurrenceEquiv] at h
  exact h

def toTarget (V : Set P) : QChannel (s.RegionBasis V) (t.RegionBasis (e.map '' V)) :=
  QChannel.reindex (e.basisEquiv V)

def fromTarget (V : Set P) : QChannel (t.RegionBasis (e.map '' V)) (s.RegionBasis V) :=
  QChannel.reindex (e.basisEquiv V).symm

theorem fromTarget_toTarget (V : Set P) (X : Operator (s.RegionBasis V)) :
    (e.fromTarget V).toLinearMap ((e.toTarget V).toLinearMap X) = X :=
  reindex_inverse_apply (e.basisEquiv V).symm X

theorem toTarget_fromTarget (V : Set P) (X : Operator (t.RegionBasis (e.map '' V))) :
    (e.toTarget V).toLinearMap ((e.fromTarget V).toLinearMap X) = X :=
  reindex_inverse_apply (e.basisEquiv V) X

def discardOccurrenceEquiv (V W : Set P) :
    ↥(s.regionSites W \ s.regionSites V) ≃
      ↥(t.regionSites (e.map '' W) \ t.regionSites (e.map '' V)) where
  toFun i := ⟨e.occurrenceMap i.val, Finset.mem_sdiff.mpr
    ⟨(e.occurrenceMap_mem_image_iff W i.val).mpr (Finset.mem_sdiff.mp i.property).1,
      fun hi ↦ (Finset.mem_sdiff.mp i.property).2
        ((e.occurrenceMap_mem_image_iff V i.val).mp hi)⟩⟩
  invFun i :=
    let j := (e.occurrenceEquiv W).symm ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩
    ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, by
      intro hjV
      have hh := (e.occurrenceMap_mem_image_iff V j.val).mpr hjV
      have hj : e.occurrenceMap j.val = i.val :=
        congrArg Subtype.val ((e.occurrenceEquiv W).apply_symm_apply
          ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)
      exact (Finset.mem_sdiff.mp i.property).2 (hj ▸ hh)⟩⟩
  left_inv i := by
    apply Subtype.ext
    exact congrArg (fun j : s.regionSites W ↦ j.val) ((e.occurrenceEquiv W).symm_apply_apply
      ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)
  right_inv i := by
    apply Subtype.ext
    exact congrArg (fun j : t.regionSites (e.map '' W) ↦ j.val) ((e.occurrenceEquiv W).apply_symm_apply
      ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)

def discardBasisEquiv (V W : Set P) :
    Basis s.localBasis (s.regionSites W \ s.regionSites V) ≃
      Basis t.localBasis (t.regionSites (e.map '' W) \ t.regionSites (e.map '' V)) :=
  Equiv.piCongrLeft' (fun i : ↥(s.regionSites W \ s.regionSites V) ↦ s.localBasis i.val)
    (e.discardOccurrenceEquiv V W)

theorem discardBasisEquiv_apply (V W : Set P)
    (ψ : Basis s.localBasis (s.regionSites W \ s.regionSites V))
    (i : ↥(s.regionSites W \ s.regionSites V)) :
    e.discardBasisEquiv V W ψ (e.discardOccurrenceEquiv V W i) = ψ i := by
  change ψ ((e.discardOccurrenceEquiv V W).symm (e.discardOccurrenceEquiv V W i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ ((e.discardOccurrenceEquiv V W).symm_apply_apply i))

/-- The original complete occurrence product is the target's exact image
region product, rather than the product over its ambient physical image. -/
def originalBasisEquiv : H.ImmersedBasis s.map ≃ t.RegionBasis (Set.range e.map) :=
  s.fullBasisEquiv.symm.trans (by
    simpa only [Source.RegionBasis, Source.regionSites_univ, Set.image_univ] using
      e.basisEquiv Set.univ)

theorem fromTarget_toTarget_state (V : Set P) (ρ : s.RegionState V) :
    (e.fromTarget V).mapState ((e.toTarget V).mapState ρ) = ρ := by
  apply QState.ext
  exact e.fromTarget_toTarget V ρ.val

theorem toTarget_fromTarget_state (V : Set P) (ρ : t.RegionState (e.map '' V)) :
    (e.toTarget V).mapState ((e.fromTarget V).mapState ρ) = ρ := by
  apply QState.ext
  exact e.toTarget_fromTarget V ρ.val

theorem fromTarget_toTarget_ancilla (V : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × s.RegionBasis V)) :
    ((e.fromTarget V).ancilla A).toLinearMap (((e.toTarget V).ancilla A).toLinearMap X) = X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.fromTarget_toTarget V (Matrix.bipartiteBlock X a b)) x) y

theorem toTarget_fromTarget_ancilla (V : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis (e.map '' V))) :
    ((e.toTarget V).ancilla A).toLinearMap (((e.fromTarget V).ancilla A).toLinearMap X) = X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.toTarget_fromTarget V (Matrix.bipartiteBlock X a b)) x) y

/-- The occurrence bijections commute with the literal inclusions of nested
source regions; the retained factor is the same physical spin. -/
theorem occurrenceEquiv_mono {V W : Set P} (hVW : V ⊆ W) (i : s.regionSites V) :
    e.occurrenceEquiv W ⟨i.val, s.regionSites_mono hVW i.property⟩ =
      ⟨(e.occurrenceEquiv V i).val,
        t.regionSites_mono (Set.image_mono hVW) (e.occurrenceEquiv V i).property⟩ := rfl

theorem occurrenceEquiv_mem_small_iff (V W : Set P) (i : s.regionSites W) :
    (e.occurrenceEquiv W i).val ∈ t.regionSites (e.map '' V) ↔ i.val ∈ s.regionSites V :=
  e.occurrenceMap_mem_image_iff V i.val

theorem basisEquiv_eq_relabelBasis (V : Set P) :
    e.basisEquiv V = relabelBasis (e.occurrenceEquiv V)
      (fun i ↦ Equiv.refl (s.localBasis i.val)) := by
  apply Equiv.ext
  intro ψ
  apply (relabelBasis (e.occurrenceEquiv V) (fun i ↦ Equiv.refl (s.localBasis i.val))).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  exact e.basisEquiv_apply_occurrenceEquiv V ψ i

theorem basisEquiv_eq_subsetBasisEquiv {V W : Set P} (hVW : V ⊆ W) :
    e.basisEquiv V = subsetBasisEquiv (e.occurrenceEquiv W)
      (fun i ↦ Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hVW)
      (t.regionSites_mono (Set.image_mono hVW))
      (fun i ↦ (e.occurrenceEquiv_mem_small_iff V W i).symm) := by
  apply Equiv.ext
  intro ψ
  apply (subsetBasisEquiv (e.occurrenceEquiv W)
    (fun i ↦ Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hVW)
    (t.regionSites_mono (Set.image_mono hVW))
    (fun i ↦ (e.occurrenceEquiv_mem_small_iff V W i).symm)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  exact e.basisEquiv_apply_occurrenceEquiv V ψ i

/-- Literal physical partial trace commutes with the source-coordinate
inclusion. This is an identity on every operator. -/
theorem restriction_toTarget {V W : Set P} (hVW : V ⊆ W) (X : Operator (s.RegionBasis W)) :
    (t.restriction (Set.image_mono hVW)).toLinearMap ((e.toTarget W).toLinearMap X) =
      (e.toTarget V).toLinearMap ((s.restriction hVW).toLinearMap X) := by
  have hh := restriction_relabel (H := s.localBasis) (H' := t.localBasis) (e.occurrenceEquiv W)
    (fun i ↦ Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hVW)
    (t.regionSites_mono (Set.image_mono hVW))
    (fun i ↦ (e.occurrenceEquiv_mem_small_iff V W i).symm) X
  rw [← e.basisEquiv_eq_relabelBasis W, ← e.basisEquiv_eq_subsetBasisEquiv hVW] at hh
  exact hh

theorem restriction_fromTarget {V W : Set P} (hVW : V ⊆ W)
    (X : Operator (t.RegionBasis (e.map '' W))) :
    (s.restriction hVW).toLinearMap ((e.fromTarget W).toLinearMap X) =
      (e.fromTarget V).toLinearMap
        ((t.restriction (Set.image_mono hVW)).toLinearMap X) := by
  have hh := congrArg (e.fromTarget V).toLinearMap
    (e.restriction_toTarget hVW ((e.fromTarget W).toLinearMap X))
  rw [e.toTarget_fromTarget W, e.fromTarget_toTarget V] at hh
  exact hh.symm

theorem restriction_toTarget_state {V W : Set P} (hVW : V ⊆ W) (ρ : s.RegionState W) :
    (t.restriction (Set.image_mono hVW)).mapState ((e.toTarget W).mapState ρ) =
      (e.toTarget V).mapState ((s.restriction hVW).mapState ρ) := by
  apply QState.ext
  exact e.restriction_toTarget hVW ρ.val

theorem restriction_fromTarget_state {V W : Set P} (hVW : V ⊆ W)
    (ρ : t.RegionState (e.map '' W)) :
    (s.restriction hVW).mapState ((e.fromTarget W).mapState ρ) =
      (e.fromTarget V).mapState ((t.restriction (Set.image_mono hVW)).mapState ρ) := by
  apply QState.ext
  exact e.restriction_fromTarget hVW ρ.val

theorem restriction_toTarget_ancilla {V W : Set P} (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × s.RegionBasis W)) :
    ((t.restriction (Set.image_mono hVW)).ancilla A).toLinearMap
        (((e.toTarget W).ancilla A).toLinearMap X) =
      ((e.toTarget V).ancilla A).toLinearMap (((s.restriction hVW).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.restriction_toTarget hVW (Matrix.bipartiteBlock X a b)) x) y

theorem restriction_fromTarget_ancilla {V W : Set P} (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × t.RegionBasis (e.map '' W))) :
    ((s.restriction hVW).ancilla A).toLinearMap (((e.fromTarget W).ancilla A).toLinearMap X) =
      ((e.fromTarget V).ancilla A).toLinearMap
        (((t.restriction (Set.image_mono hVW)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.restriction_fromTarget hVW (Matrix.bipartiteBlock X a b)) x) y

end SourceEmbedding
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.occurrenceMap_injective,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.occurrenceEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.basisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.originalBasisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_toTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toTarget_fromTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_toTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toTarget_fromTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.occurrenceEquiv_mono,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_toTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_toTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromTarget_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
