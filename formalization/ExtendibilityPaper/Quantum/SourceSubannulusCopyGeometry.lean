import ExtendibilityPaper.Quantum.SourceFiniteRecovery

/-! # Copy geometry constructed from two actual embedded subsources

Physical injectivity selects the unique point of each subsource above a
physical label. Agreement over G and separation over C are statements about
the actual host points. They imply the required equalities and disjointness
of finite tensor occurrences, without supplying any quantum identities.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace ExtendibilityPaper.SourceSubannulusCopyGeometry
open ImmersedConstraints SourceOccurrenceReadout FiniteLocalAxioms
universe u v w wL wR
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {PL : Type wL} [TopologicalSpace PL] [CompactSpace PL]
variable {PR : Type wR} [TopologicalSpace PR] [CompactSpace PR]
variable {s : Source H P} {sL : Source H PL} {sR : Source H PR}

/-- A preimage in the actual physical image. Physical injectivity below
makes this independent of the representative selected by choice. -/
def physicalPreimage (q : Source H PL) (y : q.map '' univ) : PL :=
  y.property.choose

omit [CompactSpace PL] in
@[simp] theorem map_physicalPreimage (q : Source H PL) (y : q.map '' univ) :
    q.map (physicalPreimage q y) = y.val := y.property.choose_spec.2

/-- The physical copy inside the host is the given source embedding applied
to the unique physical preimage. -/
def copyMap (e : SourceEmbedding sL s) : (sL.map '' univ) → P :=
  fun y => e.map (physicalPreimage sL y)

omit [CompactSpace P] [CompactSpace PL] in
theorem copyMap_physical (e : SourceEmbedding sL s) (y : sL.map '' univ) :
    s.map (copyMap e y) = y.val :=
  (e.physical _).trans (map_physicalPreimage sL y)

omit [CompactSpace P] [CompactSpace PL] in
/-- Pointwise agreement with the actual embedding follows from physical
injectivity, including at every label used by the finite readouts. -/
theorem copyMap_eq_of_physical (e : SourceEmbedding sL s)
    (hinj : Function.Injective sL.map) (x : PL) (y : sL.map '' univ)
    (hxy : sL.map x = y.val) : e.map x = copyMap e y := by
  exact congrArg e.map (hinj (hxy.trans (map_physicalPreimage sL y).symm))

omit [CompactSpace P] [CompactSpace PL] in
theorem range_copyMap (e : SourceEmbedding sL s)
    (hinj : Function.Injective sL.map) : range (copyMap e) = range e.map := by
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    exact ⟨physicalPreimage sL y,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨⟨sL.map x,⟨x,mem_univ _,rfl⟩⟩,?_⟩
    exact (copyMap_eq_of_physical e hinj x _ rfl).symm

omit [CompactSpace PL] in
/-- Membership keeps the actual source point, rather than identifying all
occurrences with the same physical label. -/
theorem mem_copySites_iff (e : SourceEmbedding sL s)
    (hinj : Function.Injective sL.map) (t : Finset H.Site) (i : s.Occurrence) :
    i ∈ copySites H s (copyMap e) t ↔
      i.val.1 ∈ t ∧ ∃ x : PL, e.map x = i.val.2 := by
  rw [mem_copySites,range_copyMap e hinj]
  exact and_comm

omit [CompactSpace P] [CompactSpace PL] in
private theorem physical_of_occurrence (e : SourceEmbedding sL s)
    (i : s.Occurrence) (x : PL) (hx : e.map x = i.val.2) :
    sL.map x = H.position i.val.1 :=
  (e.physical x).symm.trans ((congrArg s.map hx).trans i.property)

variable (eL : SourceEmbedding sL s) (eR : SourceEmbedding sR s)
variable (hinjL : Function.Injective sL.map) (hinjR : Function.Injective sR.map)

include hinjL hinjR in
omit [CompactSpace PL] [CompactSpace PR] in
/-- Agreement of the two actual subsource points above each selected label
implies equality of their finite occurrence sets. -/
theorem copySites_eq_of_agreement (G : Finset H.Site)
    (hleft : ∀ i ∈ G, H.position i ∈ sL.map '' univ)
    (hright : ∀ i ∈ G, H.position i ∈ sR.map '' univ)
    (hshared : ∀ i ∈ G, ∀ xL : PL, ∀ xR : PR,
      sL.map xL = H.position i → sR.map xR = H.position i →
      eL.map xL = eR.map xR) :
    copySites H s (copyMap eL) G = copySites H s (copyMap eR) G := by
  ext i
  rw [mem_copySites_iff eL hinjL,mem_copySites_iff eR hinjR]
  constructor
  · rintro ⟨hi,xL,hxL⟩
    obtain ⟨xR,_,hxR⟩ := hright i.val.1 hi
    exact ⟨hi,xR,(hshared i.val.1 hi xL xR
      (physical_of_occurrence eL i xL hxL) hxR).symm.trans hxL⟩
  · rintro ⟨hi,xR,hxR⟩
    obtain ⟨xL,_,hxL⟩ := hleft i.val.1 hi
    exact ⟨hi,xL,(hshared i.val.1 hi xL xR hxL
      (physical_of_occurrence eR i xR hxR)).trans hxR⟩

include hinjL hinjR in
omit [CompactSpace PL] [CompactSpace PR] in
/-- Distinct host points above C produce genuinely disjoint C tensor copies. -/
theorem copySites_disjoint_of_separation (C : Finset H.Site)
    (hseparate : ∀ i ∈ C, ∀ xL : PL, ∀ xR : PR,
      sL.map xL = H.position i → sR.map xR = H.position i →
      eL.map xL ≠ eR.map xR) :
    Disjoint (copySites H s (copyMap eL) C) (copySites H s (copyMap eR) C) := by
  apply Finset.disjoint_left.mpr
  intro i hiL hiR
  obtain ⟨hi,xL,hxL⟩ := (mem_copySites_iff eL hinjL C i).mp hiL
  obtain ⟨_,xR,hxR⟩ := (mem_copySites_iff eR hinjR C i).mp hiR
  exact hseparate i.val.1 hi xL xR (physical_of_occurrence eL i xL hxL)
    (physical_of_occurrence eR i xR hxR) (hxL.trans hxR.symm)

variable (p : Configuration H.Site) (W : Finset H.Site)
variable (hleft : ∀ i ∈ (W \ p.support) ∪ (p.B ∪ p.C),
  H.position i ∈ sL.map '' univ)
variable (hright : ∀ i ∈ (W \ p.support) ∪ (p.C ∪ p.D),
  H.position i ∈ sR.map '' univ)
variable (hshared : ∀ i ∈ W \ p.support, ∀ xL : PL, ∀ xR : PR,
  sL.map xL = H.position i → sR.map xR = H.position i → eL.map xL = eR.map xR)
variable (hseparate : ∀ i ∈ p.C, ∀ xL : PL, ∀ xR : PR,
  sL.map xL = H.position i → sR.map xR = H.position i → eL.map xL ≠ eR.map xR)

/-- Construct all copy data from two embedded physical subsources. The only
cross-subsource assumptions are agreement on G and separation on C. -/
def ofEmbeddings : SourceFiniteRecovery.CopyGeometry H s p W where
  leftDomain := sL.map '' univ
  rightDomain := sR.map '' univ
  leftMap := copyMap eL
  rightMap := copyMap eR
  leftPhysical := copyMap_physical eL
  rightPhysical := copyMap_physical eR
  left := hleft
  right := hright
  shared := copySites_eq_of_agreement eL eR hinjL hinjR (W \ p.support)
    (fun i hi => hleft i (Finset.mem_union_left _ hi))
    (fun i hi => hright i (Finset.mem_union_left _ hi)) hshared
  disjoint_C := copySites_disjoint_of_separation eL eR hinjL hinjR p.C hseparate

omit [CompactSpace PL] [CompactSpace PR] in
/-- This supplies the left pointwise copy equation in the direct-host
good-triple interface; it is proved from the actual physical embedding. -/
theorem ofEmbeddings_left_copy
    (i : ↥((W \ p.support) ∪ (p.B ∪ p.C))) (x : PL)
    (hx : sL.map x = H.position i.val) :
    eL.map x = (ofEmbeddings eL eR hinjL hinjR p W hleft hright hshared hseparate).leftMap
      ⟨H.position i.val,hleft i.val i.property⟩ :=
  copyMap_eq_of_physical eL hinjL x _ hx

omit [CompactSpace PL] [CompactSpace PR] in
theorem ofEmbeddings_right_copy
    (i : ↥((W \ p.support) ∪ (p.C ∪ p.D))) (x : PR)
    (hx : sR.map x = H.position i.val) :
    eR.map x = (ofEmbeddings eL eR hinjL hinjR p W hleft hright hshared hseparate).rightMap
      ⟨H.position i.val,hright i.val i.property⟩ :=
  copyMap_eq_of_physical eR hinjR x _ hx

end ExtendibilityPaper.SourceSubannulusCopyGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.map_physicalPreimage,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copyMap_physical,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copyMap_eq_of_physical,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.range_copyMap,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.mem_copySites_iff,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copySites_eq_of_agreement,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copySites_disjoint_of_separation,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings_left_copy,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings_right_copy] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
