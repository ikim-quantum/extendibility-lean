import ExtendibilityPaper.SectionNine.ReversePhysicalSeamMarginal
import ExtendibilityPaper.SectionNine.ReversePhysicalLabeledWing

/-! The two labeled physical arm marginals imply reverse extendibility.
The old intersection alone supplies the shared quantum register. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set LocalPurifiabilityEntropy ImmersedStateRecovery

private theorem labeled_readout_equation {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ] (G : Λ→Type*)
    [∀i,Fintype (G i)] [∀i,DecidableEq (G i)] (π : Ω→Λ) {W : Finset Ω} {V T J : Finset Λ}
    (hT : T⊆V) (hJ : J⊆V) (P : Type*) [Fintype P] [DecidableEq P]
    (pass : Basis (fun i => G (π i)) W≃Basis G T)
    (τ : QState ((P×Basis G (V \ T))×Basis (fun i => G (π i)) W)) (ψ : QState (P×Basis G V))
    (h : relabel (Equiv.prodCongr (Equiv.refl _) pass) τ=relabel (passive_last G P hT) ψ) :
    relabel (physicalWingCoordinates G π P hT hJ pass) τ=relabel (sharedOutputCoordinates G P hJ) ψ := by
  have cmp := congrArg (relabel ((passive_last G P hT).symm.trans (sharedOutputCoordinates G P hJ))) h
  apply cmp.trans
  apply QState.ext
  ext x y
  change ψ.val ((passive_last G P hT).symm ((passive_last G P hT) ((sharedOutputCoordinates G P hJ).symm x)))
    ((passive_last G P hT).symm ((passive_last G P hT) ((sharedOutputCoordinates G P hJ).symm y)))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

variable {E O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace O] [CompactSpace O] (s : Source H O) {D : Set E} (hD : Bornology.IsBounded D)
  (p : FiniteLocalAxioms.Configuration H.Site) (hsup : p.support⊆H.regionSites D hD)
  (P : Type*) [Fintype P] [DecidableEq P]
local notation "J" => H.regionSites D hD
local notation "G" => H.siteBasis
local notation "I₁" => (J \ p.support)∪(p.B∪p.C)
local notation "I₂" => (J \ p.support)∪(p.C∪p.D)

theorem reverse_of_labeled_readouts (σ : H.RegionState D hD) (ψ : QState (P×H.RegionBasis D hD))
    (pure : IsPure ψ) (marg : partialTraceLeft ψ.val=σ.val) {OW : Set O} (η : s.RegionState OW)
    {L R al ar ml mr : Set O} {left right : Set E}
    (leftCap : SeamMarginal hD P ψ s η L ml al left) (rightCap : SeamMarginal hD P ψ s η R mr ar right)
    (awayL : Disjoint al R) (awayR : Disjoint ar L)
    (central : ∀i : H.Site,i∈p.C ↔ H.position i∈s.map '' (L∩R))
    (readL : ∀i∈I₁,H.position i∈left) (readR : ∀i∈I₂,H.position i∈right) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates G)).mapState (p.reference G hsup σ)) := by
  obtain ⟨a₁,aL,aA,hwL,hdL,tL,htL,cL,passL,_,injL,eqL,labelsL,capL⟩ := leftCap
  obtain ⟨a₂,aR,aB,hwR,hdR,tR,htR,cR,passR,_,_,eqR,labelsR,capR⟩ := rightCap
  let O₁ := s.regionSites L
  let O₂ := s.regionSites R
  let C := O₁∩O₂
  let π := fun k : s.Occurrence => k.val.1
  have a₁x : a₁⊆O₁ \ O₂ := fun i h => Finset.mem_sdiff.mpr ⟨aL h,fun hi =>
    Set.disjoint_left.mp awayL ((s.mem_regionSites _ i).mp (aA h)) ((s.mem_regionSites _ i).mp hi)⟩
  have a₂x : a₂⊆O₂ \ O₁ := fun i h => Finset.mem_sdiff.mpr ⟨aR h,fun hi =>
    Set.disjoint_left.mp awayR ((s.mem_regionSites _ i).mp (aB h)) ((s.mem_regionSites _ i).mp hi)⟩
  have oc : s.regionSites (L∩R)=C := by ext i; simp [C,O₁,O₂]
  have hb : Bornology.IsBounded (s.map '' (L∩R)) := (isCompact_range s.continuous_map).isBounded.subset (image_subset_range ..)
  have ph : H.regionSites (s.map '' (L∩R)) hb=p.C := by ext i; exact (H.mem_regionSites _ hb i).trans (central i).symm
  have injC : InjOn s.map (L∩R) := injL.mono inter_subset_left
  let shared := ((basisCast (H:=s.localBasis) oc.symm).trans (FiniteEmbeddedWitness.basisEquiv s injC hb)).trans (basisCast ph)
  have hc' : ∀i : C,∃h : π i.val∈p.C,∀b,shared b ⟨π i.val,h⟩=b i := by
    intro i
    let z : s.regionSites (L∩R) := ⟨i.val,oc.symm ▸ i.property⟩
    let k := FiniteEmbeddedWitness.occurrenceEquiv s injC hb z
    have h : π i.val∈p.C := ph ▸ k.property
    refine ⟨h,fun b => ?_⟩
    exact FiniteEmbeddedWitness.basisEquiv_apply_occurrenceEquiv s injC hb (basisCast oc.symm b) z
  have setC : C.image π=p.C := by
    ext i
    constructor
    · intro hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
      exact (hc' ⟨z,hz⟩).choose
    · intro hi
      let k : H.regionSites (s.map '' (L∩R)) hb := ⟨i,ph.symm ▸ hi⟩
      obtain ⟨z,hz⟩ := (FiniteEmbeddedWitness.occurrenceEquiv s injC hb).surjective k
      exact Finset.mem_image.mpr ⟨z.val,oc ▸ z.property,congrArg Subtype.val hz⟩
  have h₁ : I₁⊆H.regionSites left (hD.subset hdL) := fun i h => (H.mem_regionSites ..).mpr (readL i h)
  have h₂ : I₂⊆H.regionSites right (hD.subset hdR) := fun i h => (H.mem_regionSites ..).mpr (readR i h)
  have c₁ : p.C⊆H.regionSites left (hD.subset hdL) := (Finset.subset_union_right.trans Finset.subset_union_right).trans h₁
  have c₂ : p.C⊆H.regionSites right (hD.subset hdR) := (Finset.subset_union_left.trans Finset.subset_union_right).trans h₂
  let s₀ := (nonempty_shared_of_state (relabel (overlapLeftCoordinates s.localBasis O₁ O₂)
    ((s.restriction hwL).mapState η))).some
  apply reverse_of_two_seam_caps s.localBasis H.siteBasis p hsup P O₁ O₂ a₁ a₂ a₁x a₂x
    (s.regionSites_mono hwL) (s.regionSites_mono hwR) η σ ψ pure marg shared h₁ h₂
    (H.regionSites_mono _ hD hdL) (H.regionSites_mono _ hD hdR) cL cR
    (physicalWingCoordinates G π P htL c₁ passL) (physicalWingCoordinates G π P htR c₂ passR)
  · exact preserves_trace_of_site_labels G π P htL c₁ _ _ setC eqL.symm shared hc' passL labelsL s₀
  · have part : O₂ \ a₂=C∪((O₂ \ O₁) \ a₂) := by
      ext i
      have ha : i∈a₂ → i∈O₂ ∧ i∉O₁ := fun h => Finset.mem_sdiff.mp (a₂x h)
      simp only [C,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    have sep : Disjoint C ((O₂ \ O₁) \ a₂) :=
      Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp k).1).2 (Finset.mem_inter.mp h).1
    have eq : rightUntouchedSplit s.localBasis a₂x=castSplit part sep := by
      apply Equiv.ext
      intro b
      apply Prod.ext <;> funext i <;> rfl
    rw [eq]
    exact preserves_trace_of_site_labels G π P htR c₂ part sep setC eqR.symm shared hc' passR labelsR s₀
  · exact labeled_readout_equation G π htL c₁ P passL _ _ capL
  · exact labeled_readout_equation G π htR c₂ P passR _ _ capR

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_labeled_readouts do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
