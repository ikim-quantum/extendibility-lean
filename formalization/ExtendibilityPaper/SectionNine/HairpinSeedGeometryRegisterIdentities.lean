import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCapFactors
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterChannel

/-! Coordinate identifications of the two registers of the shortened bridge.
A spin on the old embedded cut is read by its physical label. All other
old spins are read by their original material occurrence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery CutFactors
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (t : Source H P)
variable {T : Set P} (emb : InjOn t.map T) (hb : Bornology.IsBounded (t.map '' T))
variable {O L I J : Finset H.Site} (sites : H.regionSites (t.map '' T) hb=L ∪ O) (hi : I⊆O)
variable (V : Finset t.Occurrence) (hd : Disjoint I J)

def keptIndex (T : Set P) (i : t.Occurrence) : Index t :=
  ⟨i.val.1,if i∈t.regionSites T then Sum.inr () else Sum.inl ⟨i.val.2,i.property⟩⟩

theorem kept_inside (i : t.Occurrence) (h : i∈t.regionSites T) :
    keptIndex t T i=physicalIndex t i.val.1 := by simp [keptIndex,physicalIndex,h]

theorem kept_outside (i : t.Occurrence) (h : i∉t.regionSites T) :
    keptIndex t T i=oldIndex t i := by simp [keptIndex,oldIndex,h]

include emb in
theorem kept_injective : Function.Injective (keptIndex t T) := by
  intro i j e
  have eq := congrArg Sigma.fst e
  change i.val.1=j.val.1 at eq
  by_cases h : i∈t.regionSites T
  · rw [kept_inside t i h] at e
    by_cases k : j∈t.regionSites T
    · apply Subtype.ext
      exact Prod.ext eq (emb ((t.mem_regionSites _ _).mp h) ((t.mem_regionSites _ _).mp k)
        (i.property.trans ((congrArg H.position eq).trans j.property.symm)))
    · exact False.elim (old_ne_physical t j i.val.1 ((kept_outside t j k).symm.trans e.symm))
  · rw [kept_outside t i h] at e
    by_cases k : j∈t.regionSites T
    · exact False.elim (old_ne_physical t i j.val.1 (e.trans (kept_inside t j k)))
    · exact old_injective t (e.trans (kept_outside t j k))

local notation "zeds" => V \ t.regionSites T
local notation "kf" => kept t emb hb sites V hi
local notation "st" => storeFactors t zeds hd

theorem kept_image : (kf).leftSites.image (keptIndex t T)=(st).leftSites := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hm with h|h
    · obtain ⟨hc,hI⟩ := Finset.mem_filter.mp h
      rw [kept_inside t i hc]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hI,rfl⟩)
    · rw [kept_outside t i (Finset.mem_sdiff.mp h).2]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      let l := (FiniteEmbeddedWitness.occurrenceEquiv t emb hb).symm ⟨j,sites ▸ Finset.mem_union_right _ (hi hj)⟩
      exact Finset.mem_image.mpr ⟨l.val,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l.property,hj⟩),
        kept_inside t l.val l.property⟩
    · obtain ⟨i,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_union_right _ hz,kept_outside t i (Finset.mem_sdiff.mp hz).2⟩

def keptBasis : Basis t.localBasis (kf).leftSites ≃ Basis (localBasis t) (st).leftSites :=
  (imageBasisEquiv (localBasis t) _ (kept_injective t emb) _).trans (DoubledReadoutRecovery.basisCast (kept_image t emb hb sites hi V hd))

/-- The material protected block has exactly the same spin coordinates on
the joined register. -/
theorem kept_basis_labels : (keptBasis t emb hb sites hi V hd).symm.trans (kf).leftCoordinates'=(st).leftCoordinates' := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · funext i
    let j := (FiniteEmbeddedWitness.occurrenceEquiv t emb hb).symm
      ⟨i.val,sites ▸ Finset.mem_union_right _ (hi i.property)⟩
    change ψ ⟨keptIndex t T j.val,_⟩=ψ ⟨physicalIndex t i.val,_⟩
    apply eq_of_heq
    apply congr_arg_heq ψ
    exact Subtype.ext (kept_inside t j.val j.property)
  · funext j
    change ψ ⟨keptIndex t T j.val,_⟩=ψ ⟨oldIndex t j.val,_⟩
    apply eq_of_heq
    apply congr_arg_heq ψ
    exact Subtype.ext (kept_outside t j.val (Finset.mem_sdiff.mp j.property).2)

variable (Z : Finset t.Occurrence)
local notation "store₀" => storeFactors t Z hd

theorem physical_image : (I ∪ J).image (physicalIndex t)=(store₀).rightSites := Finset.image_union _ _

def physicalBasis : Basis H.siteBasis (I ∪ J) ≃ Basis (localBasis t) (store₀).rightSites :=
  (imageBasisEquiv (localBasis t) _ (physical_injective t) _).trans (DoubledReadoutRecovery.basisCast (physical_image t hd Z))

theorem physical_basis_labels : (physicalBasis t hd Z).symm.trans (unionSplit (H:=H.siteBasis) hd)=(store₀).rightCoordinates' := by
  apply Equiv.ext
  intro ψ
  rfl

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.kept_basis_labels,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.physical_basis_labels] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
