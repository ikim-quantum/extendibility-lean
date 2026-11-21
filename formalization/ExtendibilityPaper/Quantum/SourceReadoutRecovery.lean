import ExtendibilityPaper.Quantum.SourceOccurrenceReadout
import ExtendibilityPaper.Quantum.DoubledReadoutRecovery

/-! # Recovery from physical copies inside an arbitrary compact source

The host need not be equivalent to the native double. Only the actual copied
readout factors are used, with shared G and separate C occurrences.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix
open scoped BigOperators
namespace ExtendibilityPaper.SourceReadoutRecovery
open FiniteSystem ImmersedConstraints ImmersedStateRecovery
open DoubledReadoutRecovery SourceOccurrenceReadout
universe u v w
variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable (Q : AmbientSpinSystem.{u,v} F)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (s : Source Q P)
variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [ProperSpace F] in
/-- If two actual copy maps select the same source occurrences, their physical
coordinates agree. This uses equality of occurrences, not just physical labels. -/
theorem copyCoordinates_eq {T T' : Set F}
    (j : T → P)
    (j' : T' → P)
    (hj : ∀ x, s.map (j x) = x.val)
    (hj' : ∀ x, s.map (j' x) = x.val)
    (t : Finset Q.Site) (ht : ∀ i ∈ t, Q.position i ∈ T)
    (ht' : ∀ i ∈ t, Q.position i ∈ T')
    (he : copySites Q s j t = copySites Q s j' t) :
    copyBasisEquiv Q s j hj t ht =
      (basisCast he).trans (copyBasisEquiv Q s j' hj' t ht') := by
  apply Equiv.ext
  intro ψ
  funext i
  let e := copyOccurrenceEquiv Q s j hj t ht
  let e' := copyOccurrenceEquiv Q s j' hj' t ht'
  have hx : (⟨(e.symm i).val,he ▸ (e.symm i).property⟩ : copySites Q s j' t) = e'.symm i := by
    apply e'.injective
    apply Subtype.ext
    rfl
  have hp : j ⟨Q.position i.val,ht i.val i.property⟩ =
      j' ⟨Q.position i.val,ht' i.val i.property⟩ :=
    congrArg (fun x => x.val.val.2) hx
  change ψ (e.symm i) = ψ ⟨(e'.symm i).val,he.symm ▸ (e'.symm i).property⟩
  have hv : (e.symm i).val = (e'.symm i).val := congrArg (fun z => z.val) hx
  have heq : e.symm i = ⟨(e'.symm i).val,he.symm ▸ (e'.symm i).property⟩ := Subtype.ext hv
  have hd : ∀ (x y : copySites Q s j t), x = y → HEq (ψ x) (ψ y) := by
    intro x y hxy
    cases hxy
    rfl
  exact eq_of_heq (hd _ _ heq)

omit [ProperSpace F] in
/-- Disjoint physical labels cannot represent the same source occurrence,
even when the two copy maps themselves overlap. -/
theorem disjoint_copies_of_labels {T T' : Set F}
    (j : T → P)
    (j' : T' → P)
    {t t' : Finset Q.Site} (htt' : Disjoint t t') :
    Disjoint (copySites Q s j t)
      (copySites Q s j' t') := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  exact Finset.disjoint_left.mp htt'
    ((mem_copySites Q s j t i).mp hi).2
    ((mem_copySites Q s j' t' i).mp hi').2

omit [ProperSpace F] in
/-- Separation of the C copies and ordinary physical B,C,D disjointness
suffice for separation of the full two unshared readout factors. -/
theorem disjoint_copies_of_disjoint_C {T T' : Set F}
    (j : T → P)
    (j' : T' → P)
    (b c d : Finset Q.Site) (hBC : Disjoint b c) (hBD : Disjoint b d)
    (hCD : Disjoint c d)
    (hC : Disjoint (copySites Q s j c)
      (copySites Q s j' c)) :
    Disjoint (copySites Q s j (b ∪ c))
      (copySites Q s j' (c ∪ d)) := by
  rw [copySites_union,copySites_union]
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr
      ⟨disjoint_copies_of_labels Q s j j' hBC,
       disjoint_copies_of_labels Q s j j' hBD⟩,
     Finset.disjoint_union_right.mpr
      ⟨hC,disjoint_copies_of_labels Q s j j' hCD⟩⟩

/-- The selected physical pieces, their actual copy maps, and literal occurrence
geometry. No state, recovery map, or channel equation is stored here. -/
structure Regions where
  leftDomain : Set F
  rightDomain : Set F
  leftMap : leftDomain → P
  rightMap : rightDomain → P
  leftPhysical : ∀ x, s.map (leftMap x) = x.val
  rightPhysical : ∀ x, s.map (rightMap x) = x.val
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
  shared : copySites Q s leftMap G =
    copySites Q s rightMap G
  disjoint_copies : Disjoint (copySites Q s leftMap (B ∪ C))
    (copySites Q s rightMap (C ∪ D))

namespace Regions
variable (q : Regions Q s)

/-- Coordinate data assembled from the actual left and right occurrences. -/
def factors : Factors (s).localBasis (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)
    (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D) where
  shared := copySites Q s q.leftMap q.G
  left := copySites Q s q.leftMap (q.B ∪ q.C)
  right := copySites Q s q.rightMap (q.C ∪ q.D)
  disjoint_shared_left := copySites_disjoint Q s _ q.disjoint_G_BC
  disjoint_shared_right := by
    rw [q.shared]
    exact copySites_disjoint Q s _ q.disjoint_G_CD
  disjoint_left_right := q.disjoint_copies
  sharedCoordinates := copyBasisEquiv Q s q.leftMap q.leftPhysical q.G
    (fun i hi => q.left i (Finset.mem_union_left _ hi))
  leftCoordinates := (copyBasisEquiv Q s q.leftMap q.leftPhysical
    (q.B ∪ q.C) (fun i hi => q.left i (Finset.mem_union_right _ hi))).trans
      (unionSplit q.disjoint_BC)
  rightCoordinates := (copyBasisEquiv Q s q.rightMap q.rightPhysical
    (q.C ∪ q.D) (fun i hi => q.right i (Finset.mem_union_right _ hi))).trans
      (unionSplit q.disjoint_CD)

omit [ProperSpace F] in
theorem support_subset_all : (q.factors Q s).support ⊆ (s).allSites :=
  fun i _ => (s).mem_allSites i

def leftPhysicalCoordinates : Basis Q.siteBasis (q.G ∪ (q.B ∪ q.C)) ≃
    Basis Q.siteBasis q.G × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C) :=
  (unionSplit q.disjoint_G_BC).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit q.disjoint_BC))

def rightPhysicalCoordinates : Basis Q.siteBasis (q.G ∪ (q.C ∪ q.D)) ≃
    Basis Q.siteBasis q.G × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D) :=
  (unionSplit q.disjoint_G_CD).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit q.disjoint_CD))

def leftPhysicalReadout : QChannel (s).FullBasis
    (Basis Q.siteBasis q.G × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)) :=
  (QChannel.reindex (q.leftPhysicalCoordinates Q s)).comp
    (copyReadout Q s q.leftMap q.leftPhysical _ q.left)

def rightPhysicalReadout : QChannel (s).FullBasis
    (Basis Q.siteBasis q.G × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)) :=
  (QChannel.reindex (q.rightPhysicalCoordinates Q s)).comp
    (copyReadout Q s q.rightMap q.rightPhysical _ q.right)

omit [ProperSpace F] in
theorem leftCoordinates_eq :
    (copyBasisEquiv Q s q.leftMap q.leftPhysical _ q.left).trans
      (q.leftPhysicalCoordinates Q s) =
    (basisCast (copySites_union Q s q.leftMap q.G (q.B ∪ q.C))).trans
      (q.factors Q s).leftCoordinates' := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · funext i
    rfl
  · apply Prod.ext <;> funext i <;> rfl

omit [ProperSpace F] in
theorem leftReadout_eq (X : Operator (s).FullBasis) :
    ((q.factors Q s).leftReadout
      (q.support_subset_all Q s)).toLinearMap X =
      (q.leftPhysicalReadout Q s).toLinearMap X := by
  have he := q.leftCoordinates_eq Q s
  have hc := basisCast_restriction
    (copySites_union Q s q.leftMap q.G (q.B ∪ q.C))
    (show copySites Q s q.leftMap (q.G ∪ (q.B ∪ q.C)) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i)
    (show copySites Q s q.leftMap q.G ∪
        copySites Q s q.leftMap (q.B ∪ q.C) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i) X
  have hh := congrArg (QChannel.reindex (q.factors Q s).leftCoordinates').toLinearMap hc
  have he' := congrArg (fun e => (QChannel.reindex e).toLinearMap
    ((restriction (show copySites Q s q.leftMap (q.G ∪ (q.B ∪ q.C)) ⊆
      (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)) he
  exact hh.symm.trans he'.symm

omit [ProperSpace F] in
theorem rightSites_eq :
    copySites Q s q.rightMap (q.G ∪ (q.C ∪ q.D)) =
      (q.factors Q s).rightSites := by
  change _ = copySites Q s q.leftMap q.G ∪
    copySites Q s q.rightMap (q.C ∪ q.D)
  rw [copySites_union, q.shared]

omit [ProperSpace F] in
theorem rightCoordinates_eq :
    (copyBasisEquiv Q s q.rightMap q.rightPhysical _ q.right).trans
      (q.rightPhysicalCoordinates Q s) =
    (basisCast (q.rightSites_eq Q s)).trans
      (q.factors Q s).rightCoordinates' := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · funext i
    let η : Basis (s).localBasis (copySites Q s q.leftMap q.G) :=
      fun k => ψ ⟨k.val, by
        rw [copySites_union]
        exact Finset.mem_union_left _ (q.shared ▸ k.property)⟩
    have hg := congrFun (congrArg (fun e => e η)
      (copyCoordinates_eq Q s q.leftMap q.rightMap
        q.leftPhysical q.rightPhysical q.G
        (fun j hj => q.left j (Finset.mem_union_left _ hj))
        (fun j hj => q.right j (Finset.mem_union_left _ hj)) q.shared)) i
    exact hg.symm
  · apply Prod.ext <;> funext i <;> rfl

omit [ProperSpace F] in
theorem rightReadout_eq (X : Operator (s).FullBasis) :
    ((q.factors Q s).rightReadout
      (q.support_subset_all Q s)).toLinearMap X =
      (q.rightPhysicalReadout Q s).toLinearMap X := by
  have he := q.rightCoordinates_eq Q s
  have hc := basisCast_restriction (q.rightSites_eq Q s)
    (show copySites Q s q.rightMap (q.G ∪ (q.C ∪ q.D)) ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i)
    ((q.factors Q s).right_subset.trans
      (q.support_subset_all Q s)) X
  have hh := congrArg (QChannel.reindex (q.factors Q s).rightCoordinates').toLinearMap hc
  have he' := congrArg (fun e => (QChannel.reindex e).toLinearMap
    ((restriction (show copySites Q s q.rightMap (q.G ∪ (q.C ∪ q.D)) ⊆
      (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)) he
  exact hh.symm.trans he'.symm

omit [ProperSpace F] in
/-- Both C tensor factors are distinct actual source-occurrence regions. -/
theorem disjoint_C_sites :
    Disjoint (copySites Q s q.leftMap q.C)
      (copySites Q s q.rightMap q.C) :=
  q.disjoint_copies.mono
    (copySites_mono Q s q.leftMap Finset.subset_union_right)
    (copySites_mono Q s q.rightMap Finset.subset_union_left)

def extract (ρ : QState (A × (s).FullBasis)) :
    QState ((A × Basis Q.siteBasis q.G) ×
      (Basis Q.siteBasis q.B × (Basis Q.siteBasis q.C ×
        (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)))) :=
  (q.factors Q s).extract
    (q.support_subset_all Q s) ρ

def leftJointPhysicalReadout : QChannel (A × (s).FullBasis)
    ((A × Basis Q.siteBasis q.G) × (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)) :=
  (QChannel.reindex (Equiv.prodAssoc A (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.B × Basis Q.siteBasis q.C)).symm).comp
    ((q.leftPhysicalReadout Q s).ancilla A)

def rightJointPhysicalReadout : QChannel (A × (s).FullBasis)
    ((A × Basis Q.siteBasis q.G) × (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)) :=
  (QChannel.reindex (Equiv.prodAssoc A (Basis Q.siteBasis q.G)
    (Basis Q.siteBasis q.C × Basis Q.siteBasis q.D)).symm).comp
    ((q.rightPhysicalReadout Q s).ancilla A)

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The extracted doubled density has exactly the actual left physical readout. -/
theorem extract_left (ρ : QState (A × (s).FullBasis)) :
    doubledABC.mapState (q.extract Q s ρ) =
      (q.leftJointPhysicalReadout Q s).mapState ρ := by
  apply Eq.trans ((q.factors Q s).extract_left
    (q.support_subset_all Q s) ρ)
  apply QState.ext
  ext ⟨⟨a,g⟩,b,c⟩ ⟨⟨a',g'⟩,b',c'⟩
  exact congrFun (congrFun (q.leftReadout_eq Q s
    (bipartiteBlock ρ.val a a')) (g,b,c)) (g',b',c')

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The second marginal uses the actual right C occurrences and the same shared G. -/
theorem extract_right (ρ : QState (A × (s).FullBasis)) :
    doubledACD.mapState (q.extract Q s ρ) =
      (q.rightJointPhysicalReadout Q s).mapState ρ := by
  apply Eq.trans ((q.factors Q s).extract_right
    (q.support_subset_all Q s) ρ)
  apply QState.ext
  ext ⟨⟨a,g⟩,c,d⟩ ⟨⟨a',g'⟩,c',d'⟩
  exact congrFun (congrFun (q.rightReadout_eq Q s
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
    (hleft : (q.leftJointPhysicalReadout Q s).mapState ρ =
      (readBC.ancilla (A × Basis Q.siteBasis q.G)).mapState σbar)
    (hright : (q.rightJointPhysicalReadout Q s).mapState ρ =
      originalACD.mapState σbar) : LocallyExtendible σ := by
  apply (PureReferenceRecovery.locallyExtendible_iff_doubled_of_purification σ σbar hpure hm).mpr
  exact ⟨q.extract Q s ρ,
    (q.extract_left Q s ρ).trans hleft,
    (q.extract_right Q s ρ).trans hright⟩

end Regions
end ExtendibilityPaper.SourceReadoutRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceReadoutRecovery.copyCoordinates_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.disjoint_copies_of_labels,
      ``ExtendibilityPaper.SourceReadoutRecovery.disjoint_copies_of_disjoint_C,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.factors,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.leftReadout_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.rightReadout_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.disjoint_C_sites,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract_left,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract_right,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.locallyExtendible_of_readouts] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
