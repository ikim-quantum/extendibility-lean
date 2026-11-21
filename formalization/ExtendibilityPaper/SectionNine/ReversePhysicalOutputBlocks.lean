import ExtendibilityPaper.SectionNine.ReversePhysicalCapCoordinates
import ExtendibilityPaper.Quantum.FiniteSystemRelabel

/-! The physical coordinates of a capped arm factor into the cap output
and the passive physical sites. All block maps are fixed by the occupied
sites, independently of any density matrix. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight FiniteSystem MarkovTensor Matrix ImmersedConstraints Set
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {W A B C T : Finset Ω} (q : FourParts W A B C T)
variable (P : Type*) [Fintype P] [DecidableEq P]

include q in
private theorem first_three : W \ T=A∪(B∪C) := by
  ext i
  have ha : i∈A → i∉(B∪(C∪T)) := fun h => Finset.disjoint_left.mp q.left h
  have hb : i∈B → i∉(C∪T) := fun h => Finset.disjoint_left.mp q.middle h
  have hc : i∈C → i∉T := fun h => Finset.disjoint_left.mp q.right h
  rw [q.sites]
  simp only [Finset.mem_union,Finset.mem_sdiff] at *
  tauto

def passive_last {s t : Finset Ω} (h : t⊆s) :
    (P × Basis H s) ≃ (P × Basis H (s \ t)) × Basis H t :=
  (Equiv.prodCongr (Equiv.refl P) ((FiniteSystem.split h).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm

def firstThreeCoordinates : P × Basis H (W \ T) ≃ ((P×Basis H A)×Basis H B)×Basis H C :=
  let x := (castSplit (H:=H) (first_three q) (q.left.mono_right
    (Finset.union_subset_union_right Finset.subset_union_left))).trans
      (Equiv.prodCongr (Equiv.refl _) (unionSplit (q.middle.mono_right Finset.subset_union_left)))
  ((Equiv.prodCongr (Equiv.refl P) x).trans (Equiv.prodAssoc _ _ _).symm).trans
    (Equiv.prodAssoc _ _ _).symm

section Host
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {G : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source G X) {K : Set X} (hi : InjOn s.map K)
  (hb : Bornology.IsBounded (s.map '' K)) {A B C T : Finset s.Occurrence}
  (q : FourParts (s.regionSites K) A B C T)
local notation "I" => (G.regionSites (s.map '' K) hb)
local notation "𝔹" => (Basis s.localBasis)

def physicalPassive (T : Finset s.Occurrence) : Finset G.Site := T.image (fun i => i.val.1)

include hi in
private theorem passive_subset (hT : T⊆s.regionSites K) : physicalPassive s T⊆I := by
  rintro _ hx
  obtain ⟨i,hiT,rfl⟩ := Finset.mem_image.mp hx
  exact (FiniteEmbeddedWitness.occurrenceEquiv s hi hb ⟨i,hT hiT⟩).property

private theorem passive_match (hT : T⊆s.regionSites K) (i : s.regionSites K) :
    i.val∈T ↔ (FiniteEmbeddedWitness.occurrenceEquiv s hi hb i).val∈physicalPassive s T := by
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨i.val,h,rfl⟩
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have eq : FiniteEmbeddedWitness.occurrenceEquiv s hi hb ⟨j,hT hj⟩ =
        FiniteEmbeddedWitness.occurrenceEquiv s hi hb i := Subtype.ext he
    have hh := (FiniteEmbeddedWitness.occurrenceEquiv s hi hb).injective eq
    exact (congrArg Subtype.val hh : j=i.val) ▸ hj

theorem cap_output_blocks :
    ∃ (ht : physicalPassive s T⊆I)
      (head : P × Basis G.siteBasis (I \ physicalPassive s T) ≃ ((P×𝔹 A)×𝔹 B)×𝔹 C)
      (pass : Basis G.siteBasis (physicalPassive s T) ≃ 𝔹 T),
    capPhysicalCoordinates s hi q P hb =
      (passive_last G.siteBasis P ht).trans (Equiv.prodCongr head pass) := by
  have hT : T⊆s.regionSites K := by
    rw [q.sites]
    intro i hiT
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hiT))
  let e := FiniteEmbeddedWitness.occurrenceEquiv s hi hb
  let spin := fun i : s.regionSites K => Equiv.refl (s.localBasis i.val)
  let ht := passive_subset s hi hb hT
  have hm := passive_match s hi hb hT
  let hpass := (subsetBasisEquiv e spin hT ht hm).symm
  let other := (discardBasisEquiv e spin hm).symm
  refine ⟨ht,(Equiv.prodCongr (Equiv.refl P) other).trans (firstThreeCoordinates s.localBasis q P),
    hpass,?_⟩
  apply Equiv.ext
  rintro ⟨p,b⟩
  obtain ⟨⟨t,u⟩,rfl⟩ := (FiniteSystem.split (H:=G.siteBasis) ht).symm.surjective b
  have hh := relabelBasis_symm_paste e spin hT ht hm t u
  have hp : relabelBasis e spin = FiniteEmbeddedWitness.basisEquiv s hi hb := by
    apply Equiv.ext
    intro w
    funext i
    rfl
  rw [hp] at hh
  have heq : (FiniteEmbeddedWitness.basisEquiv s hi hb).symm (paste ht t u) =
      paste hT (hpass t) (other u) := hh
  change _ = (Equiv.prodCongr _ _) ((p,(FiniteSystem.split ht ((FiniteSystem.split ht).symm (t,u))).2),
    (FiniteSystem.split ht ((FiniteSystem.split ht).symm (t,u))).1)
  rw [Equiv.apply_symm_apply]
  simp only [capPhysicalCoordinates,FourParts.withSpectator,FourParts.coordinates,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply] at *
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · funext i
          change (FiniteEmbeddedWitness.basisEquiv s hi hb).symm (paste ht t u) _ = _
          rw [heq]
          have hnot : i.val∉T := fun hz => Finset.disjoint_left.mp q.left i.property
            (Finset.mem_union_right _ (Finset.mem_union_right _ hz))
          simp [paste,hnot,firstThreeCoordinates,castSplit,basisCast,unionSplit]
      · funext i
        change (FiniteEmbeddedWitness.basisEquiv s hi hb).symm (paste ht t u) _ = _
        rw [heq]
        have hnot : i.val∉T := fun hz => Finset.disjoint_left.mp q.middle i.property (Finset.mem_union_right _ hz)
        simp [paste,hnot,firstThreeCoordinates,castSplit,basisCast,unionSplit]
    · funext i
      change (FiniteEmbeddedWitness.basisEquiv s hi hb).symm (paste ht t u) _ = _
      rw [heq]
      have hnot := Finset.disjoint_left.mp q.right i.property
      simp [paste,hnot,firstThreeCoordinates,castSplit,basisCast,unionSplit]
  · funext i
    change (FiniteEmbeddedWitness.basisEquiv s hi hb).symm (paste ht t u) _ = _
    rw [heq]
    simp [paste,i.property]
end Host
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.cap_output_blocks do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
