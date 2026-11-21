import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding
import ExtendibilityPaper.Quantum.GluedSource

/-! Separated signed seam and passive occurrence coordinates are
transported separately by each actual marked source embedding. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set
variable {E L B X O : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}

def regionSplit (s : Source H B) {K A P : Set B} (part : K=A∪P) (sep : Disjoint A P) :
    s.RegionBasis K ≃ s.RegionBasis A × s.RegionBasis P :=
  castSplit (by rw [part,s.regionSites_union])
    (Finset.disjoint_left.mpr fun i hi hp => Set.disjoint_left.mp sep
      ((s.mem_regionSites _ i).mp hi) ((s.mem_regionSites _ i).mp hp))

def imageSplit (e : SourceEmbedding bs os) {K A P : Set B} (part : K=A∪P) (sep : Disjoint A P) :
    os.RegionBasis (e.map '' K) ≃ os.RegionBasis (e.map '' A) × os.RegionBasis (e.map '' P) :=
  regionSplit os (by rw [part,Set.image_union]) (Set.disjoint_image_of_injective e.injective sep)

theorem imageSplit_natural (e : SourceEmbedding bs os) {K A P : Set B} (part : K=A∪P) (sep : Disjoint A P) :
    (e.basisEquiv K).trans (imageSplit e part sep) =
    (regionSplit bs part sep).trans (Equiv.prodCongr (e.basisEquiv A) (e.basisEquiv P)) := by
  have ha : A⊆K := part ▸ Set.subset_union_left
  have hp : P⊆K := part ▸ Set.subset_union_right
  apply Equiv.ext
  intro q
  apply Prod.ext
  · funext i
    obtain ⟨j,rfl⟩ := (e.occurrenceEquiv A).surjective i
    change e.basisEquiv K q (e.occurrenceEquiv K ⟨j.val,bs.regionSites_mono ha j.property⟩) =
      e.basisEquiv A _ (e.occurrenceEquiv A j)
    rw [e.basisEquiv_apply_occurrenceEquiv,e.basisEquiv_apply_occurrenceEquiv]
    rfl
  · funext i
    obtain ⟨j,rfl⟩ := (e.occurrenceEquiv P).surjective i
    change e.basisEquiv K q (e.occurrenceEquiv K ⟨j.val,bs.regionSites_mono hp j.property⟩) =
      e.basisEquiv P _ (e.occurrenceEquiv P j)
    rw [e.basisEquiv_apply_occurrenceEquiv,e.basisEquiv_apply_occurrenceEquiv]
    rfl

/-- Splitting commutes with changing between the uncut bridge labels
and the singly glued host labels, via their common cut parent. -/
theorem cut_sheet_split (e : SourceEmbedding bs os) (j : SourceEmbedding bs xs)
    {K A P : Set B} (part : K=A∪P) (sep : Disjoint A P) :
    ((e.basisEquiv K).symm.trans (j.basisEquiv K)).trans (imageSplit j part sep) =
    (imageSplit e part sep).trans
      (Equiv.prodCongr ((e.basisEquiv A).symm.trans (j.basisEquiv A))
        ((e.basisEquiv P).symm.trans (j.basisEquiv P))) := by
  apply Equiv.ext
  intro v
  obtain ⟨q,rfl⟩ := (e.basisEquiv K).surjective v
  have he := Equiv.congr_fun (imageSplit_natural e part sep) q
  have hj := Equiv.congr_fun (imageSplit_natural j part sep) q
  dsimp only [Equiv.trans_apply,Equiv.prodCongr_apply] at he hj ⊢
  rw [Equiv.symm_apply_apply,he,hj]
  simp [Prod.map,Function.comp_apply]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.cut_sheet_split do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
