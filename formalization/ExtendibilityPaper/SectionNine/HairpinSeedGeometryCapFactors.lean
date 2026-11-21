import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCutFactors
import ExtendibilityPaper.SectionNine.HairpinRawRegisters

/-! The exact protected subsystem after the proximal endpoint is kept and
the rest of the elongated endpoint is traced out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open Set Metric
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery Hairpin Retraction
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {T : Set P} (emb : InjOn s.map T) (hb : Bornology.IsBounded (s.map '' T))
variable {O L I : Finset H.Site} (sites : H.regionSites (s.map '' T) hb=L ∪ O) (disj : Disjoint L O)
variable {B : Type*} [Fintype B] [DecidableEq B] (coords : Basis H.siteBasis L ≃ B)
variable (V : Finset s.Occurrence) (hI : I⊆O)

def kept : Factors s.localBasis (Basis H.siteBasis I) (Basis s.localBasis (V \ s.regionSites T)) (Basis s.localBasis (∅ : Finset s.Occurrence)) where
  shared := slice s T I
  left := V \ s.regionSites T
  right := ∅
  disjoint_shared_left := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 (Finset.mem_filter.mp h).1
  disjoint_shared_right := Finset.disjoint_empty_right _
  disjoint_left_right := Finset.disjoint_empty_right _
  sharedCoordinates := sliceBasis s emb hb (hI.trans (sites ▸ Finset.subset_union_right))
  leftCoordinates := Equiv.refl _
  rightCoordinates := Equiv.refl _

def erasedCoordinates :
    Basis s.localBasis (slice s T (O \ I)) ≃ Basis H.siteBasis (O \ I) :=
  sliceBasis s emb hb (Finset.sdiff_subset.trans (sites ▸ Finset.subset_union_right))

theorem keptUnion : (factors s emb hb sites disj coords V).leftSites =
    (kept s emb hb sites V hI).leftSites ∪ slice s T (O \ I) := by
  ext z
  change z∈slice s T O ∪ (V \ s.regionSites T) ↔ z∈(slice s T I ∪ (V \ s.regionSites T)) ∪ slice s T (O \ I)
  simp only [slice,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
  by_cases h : z.val.1∈I
  · simp [h,hI h]
  · simp [h,or_comm]

theorem keptDisjoint : Disjoint (kept s emb hb sites V hI).leftSites (slice s T (O \ I)) := by
  apply Finset.disjoint_left.mpr
  intro i h he
  rcases Finset.mem_union.mp h with h|h
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2).2 (Finset.mem_filter.mp h).2
  · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp he).1

theorem capLabels :
    (factors s emb hb sites disj coords V).leftCoordinates'.trans (cutLabels (outputCut hI)) =
    (DoubledReadoutRecovery.basisCast (keptUnion s emb hb sites disj coords V hI)).trans
      ((unionSplit (keptDisjoint s emb hb sites V hI)).trans
        ((kept s emb hb sites V hI).leftCoordinates'.prodCongr (erasedCoordinates (I:=I) s emb hb sites))) := by
  apply Equiv.ext
  intro ψ
  rfl

/-- Such a register survives both cap truncation and the later trace of
the complementary part of the elongated endpoint. -/
theorem memKept {i : s.Occurrence} (hi : i∈V) (h : i∈s.regionSites T → i.val.1∈I) :
    i∈(kept s emb hb sites V hI).leftSites := by
  by_cases ht : i∈s.regionSites T
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h ht⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,ht⟩)

def capReference (hV : s.regionSites T⊆V) (τ : QState (Basis s.localBasis V)) :=
  let old := factors s emb hb sites disj coords V
  let f := kept s emb hb sites V hI
  let supp := support s emb hb sites disj coords V hV
  let hs := keptUnion s emb hb sites disj coords V hI
  let hd := keptDisjoint s emb hb sites V hI
  let e := erasedCoordinates (I:=I) s emb hb sites
  let hlabels := capLabels s emb hb sites disj coords V hI
  cap_on_seed f old (outputCut (H:=H.siteBasis) hI) supp hs hd e hlabels τ

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.CutFactors.capReference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
