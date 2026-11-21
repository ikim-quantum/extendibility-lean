import ExtendibilityPaper.Quantum.DoubledOccurrenceReadout
import ExtendibilityPaper.Quantum.ImmersedStateRecovery
import ExtendibilityPaper.Quantum.PureReferenceRecovery
import ExtendibilityPaper.Quantum.FiniteSystemRecovery

/-!
# Recovery from literal doubled occurrence readouts

A positive state on the source is restricted to disjoint occurrence factors
and relabeled. The two output C coordinates come from different disjoint
occurrence sets; no identification of source sheets is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix
open scoped BigOperators

namespace ExtendibilityPaper.DoubledReadoutRecovery
open FiniteSystem ImmersedStateRecovery

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {G L R : Type*} [Fintype G] [DecidableEq G]
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Changing a finset presentation changes no occurrence coordinate. -/
def basisCast {s t : Finset Ω} (h : s = t) : Basis H s ≃ Basis H t where
  toFun ψ i := ψ ⟨i.val, h.symm ▸ i.property⟩
  invFun ψ i := ψ ⟨i.val, h ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restriction_basisCast {s t u : Finset Ω} (h : s = t)
    (hus : u ⊆ s) (hut : u ⊆ t) (X : Operator (Basis H s)) :
    (restriction hut).toLinearMap ((QChannel.reindex (basisCast h)).toLinearMap X) =
      (restriction hus).toLinearMap X := by
  subst t
  rfl

theorem basisCast_restriction {s t V : Finset Ω} (h : s = t)
    (hs : s ⊆ V) (ht : t ⊆ V) (X : Operator (Basis H V)) :
    (QChannel.reindex (basisCast h)).toLinearMap ((restriction hs).toLinearMap X) =
      (restriction ht).toLinearMap X := by
  subst t
  rfl

/-- Partial trace commutes with arbitrary separate coordinates on its two factors. -/
theorem split_readout {s t : Finset Ω} (h : Disjoint s t)
    (e : Basis H s ≃ G) (f : Basis H t ≃ L)
    (X : Operator (Basis H (s ∪ t))) :
    (QChannel.reindex e).toLinearMap ((restriction Finset.subset_union_left).toLinearMap X) =
      partialTraceRight ((QChannel.reindex ((unionSplit h).trans (Equiv.prodCongr e f))).toLinearMap X) := by
  rw [restriction_union_left h]
  ext x y
  change (∑ z : Basis H t, X ((unionSplit h).symm (e.symm x,z))
    ((unionSplit h).symm (e.symm y,z))) =
    ∑ z : L, X ((unionSplit h).symm (e.symm x,f.symm z))
      ((unionSplit h).symm (e.symm y,f.symm z))
  exact (Equiv.sum_comp f.symm _).symm

/-- Geometric tensor data only: three disjoint occurrence regions and their
physical coordinates. L and R may each contain a separate copy of C. -/
structure Factors (H : Ω → Type*) (G L R : Type*) where
  shared : Finset Ω
  left : Finset Ω
  right : Finset Ω
  disjoint_shared_left : Disjoint shared left
  disjoint_shared_right : Disjoint shared right
  disjoint_left_right : Disjoint left right
  sharedCoordinates : Basis H shared ≃ G
  leftCoordinates : Basis H left ≃ L
  rightCoordinates : Basis H right ≃ R

namespace Factors
variable (f : Factors H G L R)

def support : Finset Ω := (f.shared ∪ f.left) ∪ f.right

def leftSites : Finset Ω := f.shared ∪ f.left

def rightSites : Finset Ω := f.shared ∪ f.right

def leftCoordinates' : Basis H f.leftSites ≃ G × L :=
  (unionSplit f.disjoint_shared_left).trans
    (Equiv.prodCongr f.sharedCoordinates f.leftCoordinates)

def rightCoordinates' : Basis H f.rightSites ≃ G × R :=
  (unionSplit f.disjoint_shared_right).trans
    (Equiv.prodCongr f.sharedCoordinates f.rightCoordinates)

def coordinates : Basis H f.support ≃ (G × L) × R :=
  (unionSplit (Finset.disjoint_union_left.mpr
    ⟨f.disjoint_shared_right,f.disjoint_left_right⟩)).trans
      (Equiv.prodCongr f.leftCoordinates' f.rightCoordinates)

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
  [Fintype G] [DecidableEq G] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
theorem left_subset : f.leftSites ⊆ f.support := Finset.subset_union_left

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
  [Fintype G] [DecidableEq G] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
theorem right_subset : f.rightSites ⊆ f.support := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  · exact Finset.mem_union_right _ hi

def leftReadout {V : Finset Ω} (hV : f.support ⊆ V) : QChannel (Basis H V) (G × L) :=
  (QChannel.reindex f.leftCoordinates').comp (restriction (f.left_subset.trans hV))

def rightReadout {V : Finset Ω} (hV : f.support ⊆ V) : QChannel (Basis H V) (G × R) :=
  (QChannel.reindex f.rightCoordinates').comp (restriction (f.right_subset.trans hV))

/-- The left occurrence readout is the genuine first tensor marginal. -/
theorem leftReadout_eq {V : Finset Ω} (hV : f.support ⊆ V) (X : Operator (Basis H V)) :
    (f.leftReadout hV).toLinearMap X = partialTraceRight
      ((QChannel.reindex f.coordinates).toLinearMap ((restriction hV).toLinearMap X)) := by
  change (QChannel.reindex f.leftCoordinates').toLinearMap
    ((restriction (f.left_subset.trans hV)).toLinearMap X) = _
  exact (congrArg (QChannel.reindex f.leftCoordinates').toLinearMap
    (restriction_comp hV f.left_subset X).symm).trans (split_readout (Finset.disjoint_union_left.mpr
    ⟨f.disjoint_shared_right,f.disjoint_left_right⟩) f.leftCoordinates' f.rightCoordinates _)

/-- Exchange whole L and R factors while keeping shared G coordinates fixed. -/
def swapSides : ((G × L) × R) ≃ ((G × R) × L) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The right occurrence readout is the other genuine tensor marginal. -/
theorem rightReadout_eq {V : Finset Ω} (hV : f.support ⊆ V) (X : Operator (Basis H V)) :
    (f.rightReadout hV).toLinearMap X = partialTraceRight
      ((QChannel.reindex (f.coordinates.trans swapSides)).toLinearMap
        ((restriction hV).toLinearMap X)) := by
  have hs : f.support = f.rightSites ∪ f.left := by
    simp only [support,rightSites,Finset.union_left_comm,Finset.union_comm]
  let e : Basis H f.support ≃ Basis H (f.rightSites ∪ f.left) := basisCast hs
  have he : f.coordinates.trans swapSides = e.trans
      ((unionSplit (Finset.disjoint_union_left.mpr
        ⟨f.disjoint_shared_left,f.disjoint_left_right.symm⟩)).trans
          (Equiv.prodCongr f.rightCoordinates' f.leftCoordinates)) := by
    apply Equiv.ext
    intro ψ
    rfl
  rw [he]
  have hh := split_readout (Finset.disjoint_union_left.mpr
    ⟨f.disjoint_shared_left,f.disjoint_left_right.symm⟩)
    f.rightCoordinates' f.leftCoordinates
    ((QChannel.reindex e).toLinearMap ((restriction hV).toLinearMap X))
  have hc : (restriction (H:=H) (show f.rightSites ⊆ f.rightSites ∪ f.left from
      Finset.subset_union_left)).toLinearMap
      ((QChannel.reindex e).toLinearMap ((restriction hV).toLinearMap X)) =
      (restriction (f.right_subset.trans hV)).toLinearMap X := by
    exact (restriction_basisCast hs f.right_subset Finset.subset_union_left _).trans
      (restriction_comp hV f.right_subset X)
  exact (congrArg (QChannel.reindex f.rightCoordinates').toLinearMap hc).symm.trans hh

end Factors

variable {A B C D E : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype E] [DecidableEq E]

/-- Parenthesize the external spectator and shared physical region together. -/
def doubledCoordinates :
    (A × ((G × (B × C)) × (C × D))) ≃ ((A × G) × (B × (C × (C × D)))) where
  toFun x := ((x.1,x.2.1.1),(x.2.1.2.1,(x.2.1.2.2,x.2.2)))
  invFun x := (x.1.1,((x.1.2,(x.2.1,x.2.2.1)),x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

namespace Factors
variable (f : Factors H G (B × C) (C × D))

/-- Extract a positive doubled state by actual restriction and tensor relabeling. -/
def extract {V : Finset Ω} (hV : f.support ⊆ V)
    (ρ : QState (A × Basis H V)) : QState ((A × G) × (B × (C × (C × D)))) :=
  (QChannel.reindex ((Equiv.prodCongr (Equiv.refl A) f.coordinates).trans
    doubledCoordinates)).mapState (((restriction hV).ancilla A).mapState ρ)

def leftJointReadout {V : Finset Ω} (hV : f.support ⊆ V) :
    QChannel (A × Basis H V) ((A × G) × (B × C)) :=
  (QChannel.reindex (Equiv.prodAssoc A G (B × C)).symm).comp ((f.leftReadout hV).ancilla A)

def rightJointReadout {V : Finset Ω} (hV : f.support ⊆ V) :
    QChannel (A × Basis H V) ((A × G) × (C × D)) :=
  (QChannel.reindex (Equiv.prodAssoc A G (C × D)).symm).comp ((f.rightReadout hV).ancilla A)

/-- The ABC₁ marginal is the literal left source readout, retaining every A correlation. -/
theorem extract_left {V : Finset Ω} (hV : f.support ⊆ V)
    (ρ : QState (A × Basis H V)) :
    doubledABC.mapState (f.extract hV ρ) = (f.leftJointReadout hV).mapState ρ := by
  apply QState.ext
  ext ⟨⟨a,g⟩,b,c⟩ ⟨⟨a',g'⟩,b',c'⟩
  change doubledABC.toLinearMap (f.extract hV ρ).val ((a,g),b,c) ((a',g'),b',c') =
    (f.leftReadout hV).toLinearMap (bipartiteBlock ρ.val a a') (g,b,c) (g',b',c')
  rw [doubledABC_apply, f.leftReadout_eq]
  change (∑ c₂ : C, ∑ d : D,
    ((QChannel.reindex f.coordinates).toLinearMap
      ((restriction hV).toLinearMap (bipartiteBlock ρ.val a a')))
      ((g,(b,c)),(c₂,d)) ((g',(b',c')),(c₂,d))) = _
  simp only [partialTraceRight_apply, Fintype.sum_prod_type]

/-- The AC₂D marginal is the literal right source readout on the distinct C₂ factors. -/
theorem extract_right {V : Finset Ω} (hV : f.support ⊆ V)
    (ρ : QState (A × Basis H V)) :
    doubledACD.mapState (f.extract hV ρ) = (f.rightJointReadout hV).mapState ρ := by
  apply QState.ext
  ext ⟨⟨a,g⟩,c,d⟩ ⟨⟨a',g'⟩,c',d'⟩
  change doubledACD.toLinearMap (f.extract hV ρ).val ((a,g),c,d) ((a',g'),c',d') =
    (f.rightReadout hV).toLinearMap (bipartiteBlock ρ.val a a') (g,c,d) (g',c',d')
  rw [doubledACD_apply, f.rightReadout_eq]
  change (∑ b : B, ∑ c₁ : C,
    ((QChannel.reindex (f.coordinates.trans swapSides)).toLinearMap
      ((restriction hV).toLinearMap (bipartiteBlock ρ.val a a')))
      ((g,(c,d)),(b,c₁)) ((g',(c',d')),(b,c₁))) = _
  simp only [partialTraceRight_apply, Fintype.sum_prod_type]

/-- A single positive source density with the actual two prescribed readouts
produces a recovery channel. No doubled-state existence certificate is assumed. -/
theorem exists_recovery {V : Finset Ω} (hV : f.support ⊆ V)
    (ρ : QState (A × Basis H V))
    (σ : QState ((A × G) × (B × (C × (D × E)))))
    (hσ : LocalPurifiabilityEntropy.IsPure σ)
    (hleft : (f.leftJointReadout hV).mapState ρ = (readBC.ancilla (A × G)).mapState σ)
    (hright : (f.rightJointReadout hV).mapState ρ = originalACD.mapState σ) :
    ∃ Φ : QChannel (B × E) (B × C),
      (Φ.ancilla (A × G)).mapState ((readBE.ancilla (A × G)).mapState σ) =
        (readBC.ancilla (A × G)).mapState σ := by
  apply (recovery_iff_doubled σ hσ).mpr
  exact ⟨f.extract hV ρ,(f.extract_left hV ρ).trans hleft,
    (f.extract_right hV ρ).trans hright⟩

end Factors
namespace Actual
open DoubledOccurrenceReadout

universe u v
variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable (Q : AmbientSpinSystem.{u,v} F) {U V S : Set F}
variable [CompactSpace U] [CompactSpace V]
variable (hS : IsClosed S) (hne : S.Nonempty) (hSU : S ⊆ U) (hSV : S ⊆ V)
variable (hrel : IsOpen ((Subtype.val : ↥(U ∩ V) → F) ⁻¹' S))
local instance doubledCompact : CompactSpace (Geometry.DoubledCompactSource.Source U V S) :=
  Geometry.DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "s" => source Q hS hne hSU hSV hrel

omit [ProperSpace F] in
/-- If two actual copy maps select the same source occurrences, their physical
coordinates agree. This uses equality of occurrences, not just physical labels. -/
theorem copyCoordinates_eq {T T' : Set F}
    (j : T → Geometry.DoubledCompactSource.Source U V S)
    (j' : T' → Geometry.DoubledCompactSource.Source U V S)
    (hj : ∀ x, Geometry.DoubledCompactSource.physical U V S (j x) = x.val)
    (hj' : ∀ x, Geometry.DoubledCompactSource.physical U V S (j' x) = x.val)
    (t : Finset Q.Site) (ht : ∀ i ∈ t, Q.position i ∈ T)
    (ht' : ∀ i ∈ t, Q.position i ∈ T')
    (he : copySites Q hS hne hSU hSV hrel j t = copySites Q hS hne hSU hSV hrel j' t) :
    copyBasisEquiv Q hS hne hSU hSV hrel j hj t ht =
      (basisCast he).trans (copyBasisEquiv Q hS hne hSU hSV hrel j' hj' t ht') := by
  apply Equiv.ext
  intro ψ
  funext i
  let e := copyOccurrenceEquiv Q hS hne hSU hSV hrel j hj t ht
  let e' := copyOccurrenceEquiv Q hS hne hSU hSV hrel j' hj' t ht'
  have hx : (⟨(e.symm i).val,he ▸ (e.symm i).property⟩ : copySites Q hS hne hSU hSV hrel j' t) = e'.symm i := by
    apply e'.injective
    apply Subtype.ext
    rfl
  have hp : j ⟨Q.position i.val,ht i.val i.property⟩ =
      j' ⟨Q.position i.val,ht' i.val i.property⟩ :=
    congrArg (fun x => x.val.val.2) hx
  change ψ (e.symm i) = ψ ⟨(e'.symm i).val,he.symm ▸ (e'.symm i).property⟩
  have hv : (e.symm i).val = (e'.symm i).val := congrArg (fun z => z.val) hx
  have heq : e.symm i = ⟨(e'.symm i).val,he.symm ▸ (e'.symm i).property⟩ := Subtype.ext hv
  have hd : ∀ (x y : copySites Q hS hne hSU hSV hrel j t), x = y → HEq (ψ x) (ψ y) := by
    intro x y hxy
    cases hxy
    rfl
  exact eq_of_heq (hd _ _ heq)

omit [ProperSpace F] in
/-- Disjoint physical labels cannot represent the same source occurrence,
even when the two copy maps themselves overlap. -/
theorem disjoint_copies_of_labels {T T' : Set F}
    (j : T → Geometry.DoubledCompactSource.Source U V S)
    (j' : T' → Geometry.DoubledCompactSource.Source U V S)
    {t t' : Finset Q.Site} (htt' : Disjoint t t') :
    Disjoint (copySites Q hS hne hSU hSV hrel j t)
      (copySites Q hS hne hSU hSV hrel j' t') := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  exact Finset.disjoint_left.mp htt'
    ((mem_copySites Q hS hne hSU hSV hrel j t i).mp hi).2
    ((mem_copySites Q hS hne hSU hSV hrel j' t' i).mp hi').2

omit [ProperSpace F] in
/-- Separation of the C copies and ordinary physical B,C,D disjointness
suffice for separation of the full two unshared readout factors. -/
theorem disjoint_copies_of_disjoint_C {T T' : Set F}
    (j : T → Geometry.DoubledCompactSource.Source U V S)
    (j' : T' → Geometry.DoubledCompactSource.Source U V S)
    (b c d : Finset Q.Site) (hBC : Disjoint b c) (hBD : Disjoint b d)
    (hCD : Disjoint c d)
    (hC : Disjoint (copySites Q hS hne hSU hSV hrel j c)
      (copySites Q hS hne hSU hSV hrel j' c)) :
    Disjoint (copySites Q hS hne hSU hSV hrel j (b ∪ c))
      (copySites Q hS hne hSU hSV hrel j' (c ∪ d)) := by
  rw [copySites_union,copySites_union]
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr
      ⟨disjoint_copies_of_labels Q hS hne hSU hSV hrel j j' hBC,
       disjoint_copies_of_labels Q hS hne hSU hSV hrel j j' hBD⟩,
     Finset.disjoint_union_right.mpr
      ⟨hC,disjoint_copies_of_labels Q hS hne hSU hSV hrel j j' hCD⟩⟩

/-- The selected physical pieces, their actual copy maps, and literal occurrence
geometry. No state, recovery map, or channel equation is stored here. -/
structure Regions where
  leftDomain : Set F
  rightDomain : Set F
  leftMap : leftDomain → Geometry.DoubledCompactSource.Source U V S
  rightMap : rightDomain → Geometry.DoubledCompactSource.Source U V S
  leftPhysical : ∀ x, Geometry.DoubledCompactSource.physical U V S (leftMap x) = x.val
  rightPhysical : ∀ x, Geometry.DoubledCompactSource.physical U V S (rightMap x) = x.val
  G : Finset Q.Site
  B : Finset Q.Site
  C : Finset Q.Site
  D : Finset Q.Site
  disjoint_G_BC : Disjoint G (B ∪ C)
  disjoint_G_CD : Disjoint G (C ∪ D)
  disjoint_BC : Disjoint B C
  disjoint_CD : Disjoint C D
  left : ∀ i ∈ G ∪ (B ∪ C), Q.position i ∈ leftDomain
  right : ∀ i ∈ G ∪ (C ∪ D), Q.position i ∈ rightDomain
  shared : copySites Q hS hne hSU hSV hrel leftMap G =
    copySites Q hS hne hSU hSV hrel rightMap G
  disjoint_copies : Disjoint (copySites Q hS hne hSU hSV hrel leftMap (B ∪ C))
    (copySites Q hS hne hSU hSV hrel rightMap (C ∪ D))

namespace Regions
variable (q : Regions Q hS hne hSU hSV hrel)

/-- Coordinate data assembled from the actual left and right occurrences. -/
def factors : Factors (s).localBasis (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)
    (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D) where
  shared := copySites Q hS hne hSU hSV hrel q.leftMap q.G
  left := copySites Q hS hne hSU hSV hrel q.leftMap (q.B ∪ q.C)
  right := copySites Q hS hne hSU hSV hrel q.rightMap (q.C ∪ q.D)
  disjoint_shared_left := copySites_disjoint Q hS hne hSU hSV hrel _ q.disjoint_G_BC
  disjoint_shared_right := by
    rw [q.shared]
    exact copySites_disjoint Q hS hne hSU hSV hrel _ q.disjoint_G_CD
  disjoint_left_right := q.disjoint_copies
  sharedCoordinates := copyBasisEquiv Q hS hne hSU hSV hrel q.leftMap q.leftPhysical q.G
    (fun i hi => q.left i (Finset.mem_union_left _ hi))
  leftCoordinates := (copyBasisEquiv Q hS hne hSU hSV hrel q.leftMap q.leftPhysical
    (q.B ∪ q.C) (fun i hi => q.left i (Finset.mem_union_right _ hi))).trans
      (unionSplit q.disjoint_BC)
  rightCoordinates := (copyBasisEquiv Q hS hne hSU hSV hrel q.rightMap q.rightPhysical
    (q.C ∪ q.D) (fun i hi => q.right i (Finset.mem_union_right _ hi))).trans
      (unionSplit q.disjoint_CD)

omit [ProperSpace F] in
theorem support_subset_all : (q.factors Q hS hne hSU hSV hrel).support ⊆ (s).allSites :=
  fun i _ => (s).mem_allSites i

def leftPhysicalCoordinates : Basis Q.siteBasis (q.G ∪ (q.B ∪ q.C)) ≃
    Basis Q.siteBasis q.G × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C) :=
  (unionSplit q.disjoint_G_BC).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit q.disjoint_BC))

def rightPhysicalCoordinates : Basis Q.siteBasis (q.G ∪ (q.C ∪ q.D)) ≃
    Basis Q.siteBasis q.G × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D) :=
  (unionSplit q.disjoint_G_CD).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit q.disjoint_CD))

def leftPhysicalReadout : QChannel (s).FullBasis
    (Basis Q.siteBasis q.G × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)) :=
  (QChannel.reindex (q.leftPhysicalCoordinates Q hS hne hSU hSV hrel)).comp
    (copyReadout Q hS hne hSU hSV hrel q.leftMap q.leftPhysical _ q.left)

def rightPhysicalReadout : QChannel (s).FullBasis
    (Basis Q.siteBasis q.G × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)) :=
  (QChannel.reindex (q.rightPhysicalCoordinates Q hS hne hSU hSV hrel)).comp
    (copyReadout Q hS hne hSU hSV hrel q.rightMap q.rightPhysical _ q.right)

omit [ProperSpace F] in
theorem leftCoordinates_eq :
    (copyBasisEquiv Q hS hne hSU hSV hrel q.leftMap q.leftPhysical _ q.left).trans
      (q.leftPhysicalCoordinates Q hS hne hSU hSV hrel) =
    (basisCast (copySites_union Q hS hne hSU hSV hrel q.leftMap q.G (q.B ∪ q.C))).trans
      (q.factors Q hS hne hSU hSV hrel).leftCoordinates' := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · funext i
    rfl
  · apply Prod.ext <;> funext i <;> rfl

omit [ProperSpace F] in
theorem leftReadout_eq (X : Operator (s).FullBasis) :
    ((q.factors Q hS hne hSU hSV hrel).leftReadout
      (q.support_subset_all Q hS hne hSU hSV hrel)).toLinearMap X =
      (q.leftPhysicalReadout Q hS hne hSU hSV hrel).toLinearMap X := by
  have he := q.leftCoordinates_eq Q hS hne hSU hSV hrel
  have hc := basisCast_restriction
    (copySites_union Q hS hne hSU hSV hrel q.leftMap q.G (q.B ∪ q.C))
    (show copySites Q hS hne hSU hSV hrel q.leftMap (q.G ∪ (q.B ∪ q.C)) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i)
    (show copySites Q hS hne hSU hSV hrel q.leftMap q.G ∪
        copySites Q hS hne hSU hSV hrel q.leftMap (q.B ∪ q.C) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i) X
  have hh := congrArg (QChannel.reindex (q.factors Q hS hne hSU hSV hrel).leftCoordinates').toLinearMap hc
  have he' := congrArg (fun e => (QChannel.reindex e).toLinearMap
    ((restriction (show copySites Q hS hne hSU hSV hrel q.leftMap (q.G ∪ (q.B ∪ q.C)) ⊆
      (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)) he
  exact hh.symm.trans he'.symm

omit [ProperSpace F] in
theorem rightSites_eq :
    copySites Q hS hne hSU hSV hrel q.rightMap (q.G ∪ (q.C ∪ q.D)) =
      (q.factors Q hS hne hSU hSV hrel).rightSites := by
  change _ = copySites Q hS hne hSU hSV hrel q.leftMap q.G ∪
    copySites Q hS hne hSU hSV hrel q.rightMap (q.C ∪ q.D)
  rw [copySites_union, q.shared]

omit [ProperSpace F] in
theorem rightCoordinates_eq :
    (copyBasisEquiv Q hS hne hSU hSV hrel q.rightMap q.rightPhysical _ q.right).trans
      (q.rightPhysicalCoordinates Q hS hne hSU hSV hrel) =
    (basisCast (q.rightSites_eq Q hS hne hSU hSV hrel)).trans
      (q.factors Q hS hne hSU hSV hrel).rightCoordinates' := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · funext i
    let η : Basis (s).localBasis (copySites Q hS hne hSU hSV hrel q.leftMap q.G) :=
      fun k => ψ ⟨k.val, by
        rw [copySites_union]
        exact Finset.mem_union_left _ (q.shared ▸ k.property)⟩
    have hg := congrFun (congrArg (fun e => e η)
      (copyCoordinates_eq Q hS hne hSU hSV hrel q.leftMap q.rightMap
        q.leftPhysical q.rightPhysical q.G
        (fun j hj => q.left j (Finset.mem_union_left _ hj))
        (fun j hj => q.right j (Finset.mem_union_left _ hj)) q.shared)) i
    exact hg.symm
  · apply Prod.ext <;> funext i <;> rfl

omit [ProperSpace F] in
theorem rightReadout_eq (X : Operator (s).FullBasis) :
    ((q.factors Q hS hne hSU hSV hrel).rightReadout
      (q.support_subset_all Q hS hne hSU hSV hrel)).toLinearMap X =
      (q.rightPhysicalReadout Q hS hne hSU hSV hrel).toLinearMap X := by
  have he := q.rightCoordinates_eq Q hS hne hSU hSV hrel
  have hc := basisCast_restriction (q.rightSites_eq Q hS hne hSU hSV hrel)
    (show copySites Q hS hne hSU hSV hrel q.rightMap (q.G ∪ (q.C ∪ q.D)) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i)
    ((q.factors Q hS hne hSU hSV hrel).right_subset.trans
      (q.support_subset_all Q hS hne hSU hSV hrel)) X
  have hh := congrArg (QChannel.reindex (q.factors Q hS hne hSU hSV hrel).rightCoordinates').toLinearMap hc
  have he' := congrArg (fun e => (QChannel.reindex e).toLinearMap
    ((restriction (show copySites Q hS hne hSU hSV hrel q.rightMap (q.G ∪ (q.C ∪ q.D)) ⊆
      (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)) he
  exact hh.symm.trans he'.symm

omit [ProperSpace F] in
/-- Both C tensor factors are distinct actual source-occurrence regions. -/
theorem disjoint_C_sites :
    Disjoint (copySites Q hS hne hSU hSV hrel q.leftMap q.C)
      (copySites Q hS hne hSU hSV hrel q.rightMap q.C) :=
  q.disjoint_copies.mono
    (copySites_mono Q hS hne hSU hSV hrel q.leftMap Finset.subset_union_right)
    (copySites_mono Q hS hne hSU hSV hrel q.rightMap Finset.subset_union_left)

def extract (ρ : QState (A × (s).FullBasis)) :
    QState ((A × Basis Q.siteBasis q.G) ×
      (Basis Q.siteBasis q.B × (Basis Q.siteBasis q.C ×
        (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)))) :=
  (q.factors Q hS hne hSU hSV hrel).extract
    (q.support_subset_all Q hS hne hSU hSV hrel) ρ

def leftJointPhysicalReadout : QChannel (A × (s).FullBasis)
    ((A × Basis Q.siteBasis q.G) × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)) :=
  (QChannel.reindex (Equiv.prodAssoc A (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)).symm).comp
    ((q.leftPhysicalReadout Q hS hne hSU hSV hrel).ancilla A)

def rightJointPhysicalReadout : QChannel (A × (s).FullBasis)
    ((A × Basis Q.siteBasis q.G) × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)) :=
  (QChannel.reindex (Equiv.prodAssoc A (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)).symm).comp
    ((q.rightPhysicalReadout Q hS hne hSU hSV hrel).ancilla A)

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The extracted doubled density has exactly the actual left physical readout. -/
theorem extract_left (ρ : QState (A × (s).FullBasis)) :
    doubledABC.mapState (q.extract Q hS hne hSU hSV hrel ρ) =
      (q.leftJointPhysicalReadout Q hS hne hSU hSV hrel).mapState ρ := by
  apply Eq.trans ((q.factors Q hS hne hSU hSV hrel).extract_left
    (q.support_subset_all Q hS hne hSU hSV hrel) ρ)
  apply QState.ext
  ext ⟨⟨a,g⟩,b,c⟩ ⟨⟨a',g'⟩,b',c'⟩
  exact congrFun (congrFun (q.leftReadout_eq Q hS hne hSU hSV hrel
    (bipartiteBlock ρ.val a a')) (g,b,c)) (g',b',c')

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The second marginal uses the actual right C occurrences and the same shared G. -/
theorem extract_right (ρ : QState (A × (s).FullBasis)) :
    doubledACD.mapState (q.extract Q hS hne hSU hSV hrel ρ) =
      (q.rightJointPhysicalReadout Q hS hne hSU hSV hrel).mapState ρ := by
  apply Eq.trans ((q.factors Q hS hne hSU hSV hrel).extract_right
    (q.support_subset_all Q hS hne hSU hSV hrel) ρ)
  apply QState.ext
  ext ⟨⟨a,g⟩,c,d⟩ ⟨⟨a',g'⟩,c',d'⟩
  exact congrFun (congrFun (q.rightReadout_eq Q hS hne hSU hSV hrel
    (bipartiteBlock ρ.val a a')) (g,c,d)) (g',c',d')

omit [ProperSpace F] in
/-- Actual positive doubled-source readouts imply local extendibility of the
reference. The purifier A×G may be singular and nonminimal; it is retained jointly. -/
theorem locallyExtendible_of_readouts (ρ : QState (A × (s).FullBasis))
    (σ : QState (Basis Q.siteBasis q.B × (Basis Q.siteBasis q.C × (Basis Q.siteBasis q.D × E))))
    (σbar : QState ((A × Basis Q.siteBasis q.G) ×
      (Basis Q.siteBasis q.B × (Basis Q.siteBasis q.C × (Basis Q.siteBasis q.D × E)))))
    (hpure : LocalPurifiabilityEntropy.IsPure σbar)
    (hm : partialTraceLeft σbar.val = σ.val)
    (hleft : (q.leftJointPhysicalReadout Q hS hne hSU hSV hrel).mapState ρ =
      (readBC.ancilla (A × Basis Q.siteBasis q.G)).mapState σbar)
    (hright : (q.rightJointPhysicalReadout Q hS hne hSU hSV hrel).mapState ρ =
      originalACD.mapState σbar) : LocallyExtendible σ := by
  apply (PureReferenceRecovery.locallyExtendible_iff_doubled_of_purification σ σbar hpure hm).mpr
  exact ⟨q.extract Q hS hne hSU hSV hrel ρ,
    (q.extract_left Q hS hne hSU hSV hrel ρ).trans hleft,
    (q.extract_right Q hS hne hSU hSV hrel ρ).trans hright⟩

end Regions
end Actual
end ExtendibilityPaper.DoubledReadoutRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledReadoutRecovery.split_readout,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.leftReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.rightReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract_left,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract_right,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.exists_recovery,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.copyCoordinates_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.disjoint_copies_of_labels,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.disjoint_copies_of_disjoint_C,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.factors,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.leftReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.rightReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.disjoint_C_sites,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract_left,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract_right,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.locallyExtendible_of_readouts] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
