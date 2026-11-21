import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformChain

/-! Splitting a jointly embedded material cut into its physical endpoint and
prefix factors, keeping all remaining material occurrences as spectators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {T : Set P} (emb : InjOn s.map T) (hb : Bornology.IsBounded (s.map '' T))
variable {O L : Finset H.Site} (sites : H.regionSites (s.map '' T) hb=L ∪ O) (disj : Disjoint L O)

def slice (T : Set P) (J : Finset H.Site) :=
  (s.regionSites T).filter (fun z => z.val.1∈J)

def sliceBasis {J : Finset H.Site} (hJ : J⊆H.regionSites (s.map '' T) hb) :
    Basis s.localBasis (slice s T J) ≃ Basis H.siteBasis J where
  toFun ψ j := ψ ⟨((FiniteEmbeddedWitness.occurrenceEquiv s emb hb).symm ⟨j.val,hJ j.property⟩).val,
    Finset.mem_filter.mpr ⟨((FiniteEmbeddedWitness.occurrenceEquiv s emb hb).symm _).property,j.property⟩⟩
  invFun ψ i := ψ ⟨i.val.val.1,(Finset.mem_filter.mp i.property).2⟩
  right_inv _ := rfl
  left_inv ψ := by
    funext i
    let z : s.regionSites T := ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
    let e := FiniteEmbeddedWitness.occurrenceEquiv s emb hb
    have he : e.symm (e z)=z := e.symm_apply_apply z
    have hev : (e.symm (e z)).val=i.val := congrArg Subtype.val he
    have h' : (⟨(e.symm (e z)).val,Finset.mem_filter.mpr ⟨(e.symm _).property,
        (Finset.mem_filter.mp i.property).2⟩⟩ : slice s T J) = i := Subtype.ext hev
    exact eq_of_heq (congr_arg_heq ψ h')

include emb hb sites in
theorem slice_union : slice s T O ∪ slice s T L=s.regionSites T := by
  ext z
  simp only [slice,Finset.mem_union,Finset.mem_filter]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    have hx := (FiniteEmbeddedWitness.occurrenceEquiv s emb hb ⟨z,h⟩).property
    change z.val.1 ∈ H.regionSites (s.map '' T) hb at hx
    rw [sites,Finset.mem_union] at hx
    exact hx.elim (fun hL => Or.inr ⟨h,hL⟩) (fun hO => Or.inl ⟨h,hO⟩)

include disj in
theorem slice_disjoint : Disjoint (slice s T O) (slice s T L) := by
  apply Finset.disjoint_left.mpr
  intro z ho hl
  exact Finset.disjoint_left.mp disj (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp ho).2

variable {B : Type*} [Fintype B] [DecidableEq B] (coords : Basis H.siteBasis L ≃ B)
variable (V : Finset s.Occurrence)

/-- Outside occurrences may include other sheets that lie at the same
physical position as a retained site. -/
def factors : Factors s.localBasis (Basis H.siteBasis O) (Basis s.localBasis (V \ s.regionSites T)) B where
  shared := slice s T O
  left := V \ s.regionSites T
  right := slice s T L
  disjoint_shared_left := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 (Finset.mem_filter.mp h).1
  disjoint_shared_right := slice_disjoint s disj
  disjoint_left_right := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp k).1
  sharedCoordinates := sliceBasis s emb hb (sites ▸ Finset.subset_union_right)
  leftCoordinates := Equiv.refl _
  rightCoordinates := (sliceBasis s emb hb (sites ▸ Finset.subset_union_left)).trans coords

theorem rightSites : (factors s emb hb sites disj coords V).rightSites=s.regionSites T := slice_union s emb hb sites

theorem support (hV : s.regionSites T⊆V) : (factors s emb hb sites disj coords V).support ⊆ V := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact hV (Finset.mem_filter.mp h).1
    · exact (Finset.mem_sdiff.mp h).1
  · exact hV (Finset.mem_filter.mp h).1

theorem leftSites {i : s.Occurrence} (hi : i∈V) (h : i∈s.regionSites T → i.val.1∉L) :
    i∈(factors s emb hb sites disj coords V).leftSites := by
  by_cases ht : i∈s.regionSites T
  · have hx := (FiniteEmbeddedWitness.occurrenceEquiv s emb hb ⟨i,ht⟩).property
    change i.val.1 ∈ H.regionSites (s.map '' T) hb at hx
    rw [sites,Finset.mem_union] at hx
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hx.resolve_left (h ht)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,ht⟩)

theorem rightCoordinates :
    (factors s emb hb sites disj coords V).rightCoordinates' =
      (DoubledReadoutRecovery.basisCast (rightSites s emb hb sites disj coords V)).trans
      ((FiniteEmbeddedWitness.basisEquiv s emb hb).trans ((DoubledReadoutRecovery.basisCast sites).trans
        (((unionSplit disj).trans (coords.prodCongr (Equiv.refl _))).trans (Equiv.prodComm _ _)))) := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · rfl
  · rfl

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors.rightCoordinates,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors.leftSites] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
