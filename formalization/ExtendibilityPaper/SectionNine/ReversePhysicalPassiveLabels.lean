import ExtendibilityPaper.SectionNine.ReversePhysicalCutFactors
import ExtendibilityPaper.SectionNine.ReversePhysicalOutputBlocks

/-! The unmodified coordinates in the two cap decompositions carry the
same physical spin labels on every basis vector. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set SectionEight SectionEight.BoundaryQuantum

section Host
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X) {K : Set X} (hi : InjOn s.map K)
  (hb : Bornology.IsBounded (s.map '' K)) {A B C T : Finset s.Occurrence}
  (q : FourParts (s.regionSites K) A B C T) (P : Type*) [Fintype P] [DecidableEq P]
local notation "I" => H.regionSites (s.map '' K) hb
local notation "Tₚ" => physicalPassive s T

theorem output_passive_labels (ht : Tₚ⊆I)
    (head : P×Basis H.siteBasis (I \ Tₚ)≃((P×Basis s.localBasis A)×Basis s.localBasis B)×Basis s.localBasis C)
    (pass : Basis H.siteBasis Tₚ≃Basis s.localBasis T)
    (eq : capPhysicalCoordinates s hi q P hb=(passive_last H.siteBasis P ht).trans (Equiv.prodCongr head pass))
    (witness : P×Basis H.siteBasis (I \ Tₚ)) (i : T) (b : Basis H.siteBasis Tₚ) :
    pass b i = b ⟨i.val.val.1,Finset.mem_image_of_mem _ i.property⟩ := by
  let cfg := (passive_last H.siteBasis P ht).symm (witness,b)
  have h := congrArg (fun v => v.2 i) (Equiv.congr_fun eq cfg)
  rw [Equiv.trans_apply,show passive_last H.siteBasis P ht cfg=(witness,b) from Equiv.apply_symm_apply ..] at h
  have hT : i.val∈s.regionSites K := q.sites ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ i.property))
  let k : s.regionSites K := ⟨i.val,hT⟩
  change (FiniteEmbeddedWitness.basisEquiv s hi hb).symm cfg.2 k = pass b i at h
  rw [FiniteEmbeddedWitness.basisEquiv_symm_apply] at h
  apply h.symm.trans
  change paste ht b witness.2 (FiniteEmbeddedWitness.occurrenceEquiv s hi hb k)=_
  simp only [paste,dite_eq_left (show (FiniteEmbeddedWitness.occurrenceEquiv s hi hb k).val∈Tₚ from Finset.mem_image_of_mem _ i.property)]
  rfl
end Host

section Old
variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r) (e : SourceEmbedding bs os) (K : Set B)
local notation "M" => (cutActive g K)
local notation "ret" => (g.eR.map '' K)
local notation "oldK" => (os.regionSites (e.map '' K))
local notation "oldA" => (os.regionSites (e.map '' M))
local notation "rest" => (xs.regionSites (ret \ g.C))

theorem input_passive_labels (hC : g.C⊆ret) (hA : oldA⊆oldK)
    (active : Basis os.localBasis oldA≃xs.RegionBasis g.C) (pass : Basis os.localBasis (oldK \ oldA)≃Basis xs.localBasis rest)
    (eq : ((e.basisEquiv K).symm.trans (g.eR.basisEquiv K)).trans (retainedInputCoordinates g hC)=
      (seamSplit os.localBasis oldK oldA hA).trans (Equiv.prodCongr active pass))
    (witness : Basis os.localBasis oldA) (i : ↥(oldK \ oldA)) :
    ∃ j : rest, j.val.val.1=i.val.val.1 ∧ ∀b, HEq (pass b j) (b i) := by
  let i₀ : oldK := ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
  let k := (e.occurrenceEquiv K).symm i₀
  let l := g.eR.occurrenceEquiv K k
  have oldEq : (e.occurrenceEquiv K k).val=i.val := congrArg Subtype.val ((e.occurrenceEquiv K).apply_symm_apply i₀)
  have hp : l.val∈rest := by
    apply (xs.mem_regionSites _ _).mpr
    refine ⟨(xs.mem_regionSites _ _).mp l.property,?_⟩
    intro bad
    have mid : k.val.val.2∈M := ⟨(bs.mem_regionSites _ _).mp k.property,bad⟩
    have hOld : (e.occurrenceEquiv K k).val∈oldA :=
      (os.mem_regionSites _ _).mpr (mem_image_of_mem e.map mid)
    exact (Finset.mem_sdiff.mp i.property).2 (oldEq ▸ hOld)
  let j : rest := ⟨l.val,hp⟩
  refine ⟨j,rfl,fun b => ?_⟩
  let cfg := (seamSplit os.localBasis oldK oldA hA).symm (witness,b)
  have h := congrArg (fun v => v.2 j) (Equiv.congr_fun eq cfg)
  simp only [Equiv.trans_apply] at h
  rw [show seamSplit os.localBasis oldK oldA hA cfg=(witness,b) from Equiv.apply_symm_apply ..] at h
  change g.eR.basisEquiv K ((e.basisEquiv K).symm cfg) (g.eR.occurrenceEquiv K k) = pass b j at h
  rw [g.eR.basisEquiv_apply_occurrenceEquiv,e.basisEquiv_symm_apply] at h
  apply heq_of_eq
  apply h.symm.trans
  change paste hA witness b (e.occurrenceEquiv K k)=_
  have hh : (e.occurrenceEquiv K k).val∉oldA := oldEq ▸ (Finset.mem_sdiff.mp i.property).2
  simp only [paste,dite_eq_right hh]
  exact eq_of_heq (congr_arg_heq b (Subtype.ext oldEq))
end Old
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.input_passive_labels,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.output_passive_labels] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
