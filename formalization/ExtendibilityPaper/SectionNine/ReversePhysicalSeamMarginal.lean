import ExtendibilityPaper.SectionNine.ReversePhysicalPassiveLabels
import ExtendibilityPaper.SectionNine.ReversePhysicalSharedCoordinate
import ExtendibilityPaper.SectionNine.ReversePhysicalSiteReadout
import ExtendibilityPaper.SectionNine.ReversePhysicalOutputBlocks
import ExtendibilityPaper.SectionNine.ReversePhysicalCutIncidence

/-! A single-cap equation in physical coordinates. The channel acts
on the old seam alone and its output is the purifying system together
with the physical sites outside the passive block. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set SectionEight SectionEight.BoundaryQuantum

private theorem reindex_attached_blocks {A T B V Z G D : Type*}
    [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] [Fintype G] [DecidableEq G]
    [Fintype D] [DecidableEq D]
    (cap : QChannel A B) (input : QState (A×T)) (ψ : QState D)
    (oldP : T≃Z) (head : G≃B) (pass : V≃Z) (split : D≃G×V)
    (eq : relabel (Equiv.prodCongr (Equiv.refl B) oldP) ((amplifyLeft cap).mapState input)=
      relabel (split.trans (Equiv.prodCongr head pass)) ψ) :
    relabel (Equiv.prodCongr (Equiv.refl G) (oldP.trans pass.symm))
        ((amplifyLeft ((QChannel.reindex head.symm).comp cap)).mapState input)=relabel split ψ := by
  apply QState.ext
  ext ⟨b,x⟩ ⟨b',x'⟩
  have h := congrFun (congrFun (congrArg QState.val eq) (head b,pass x)) (head b',pass x')
  change _ = ψ.val (split.symm (head.symm (head b),pass.symm (pass x)))
      (split.symm (head.symm (head b'),pass.symm (pass x'))) at h
  simpa [relabel,QChannel.mapState,QChannel.reindex,QChannel.comp,amplifyLeft,Matrix.tensorMapIdLM_apply,
    Matrix.tensorMapId_apply,Matrix.equivReindexMap,Matrix.reindex_apply,Matrix.submatrix_apply] using h

variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r) (e : SourceEmbedding bs os) (K : Set B)
local notation "M" => (cutActive g K)
local notation "ret" => (g.eR.map '' K)
local notation "outK" => (g.eL.map '' VL ∪ ret)
local notation "oldK" => (os.regionSites (e.map '' K))
local notation "oldA" => (os.regionSites (e.map '' M))

private theorem embedded_site_labels (V : Set B) :
    physicalPassive os (os.regionSites (e.map '' V))=physicalPassive bs (bs.regionSites V) := by
  ext i
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,hz⟩ := (e.occurrenceEquiv V).surjective ⟨k,hk⟩
    refine Finset.mem_image.mpr ⟨z.val,z.property,?_⟩
    exact congrArg (fun q : os.regionSites (e.map '' V) => q.val.val.1) hz
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    let z := e.occurrenceEquiv V ⟨k,hk⟩
    exact Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩

/-- A physical single-arm readout equation expressed using a channel on
old occurrence sites and ambient physical output spins. -/
def SeamMarginal {D : Set E} (hD : Bornology.IsBounded D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P×H.RegionBasis D hD)) (os : Source H O) {OW : Set O} (η : os.RegionState OW)
    (read arm ann : Set O) (phys : Set E) : Prop :=
  ∃ (A : Finset os.Occurrence) (hA : A⊆os.regionSites read) (_ : A⊆os.regionSites ann)
    (hw : read⊆OW) (hd : phys⊆D) (T : Finset H.Site) (ht : T⊆H.regionSites phys (hD.subset hd))
    (cap : QChannel (Basis os.localBasis A) (P×Basis H.siteBasis (H.regionSites phys (hD.subset hd) \ T)))
    (pass : Basis os.localBasis (os.regionSites read \ A) ≃ Basis H.siteBasis T),
    read⊆arm ∧ InjOn os.map read ∧ T=physicalPassive os (os.regionSites read \ A) ∧
    (∀i : ↥(os.regionSites read \ A), ∃ h : i.val.val.1∈T, ∀b, pass b ⟨i.val.val.1,h⟩=b i) ∧
    relabel (Equiv.prodCongr (Equiv.refl _) pass)
      ((amplifyLeft cap).mapState (relabel (seamSplit os.localBasis (os.regionSites read) A hA) ((os.restriction hw).mapState η))) =
      relabel (passive_last H.siteBasis P ht) (((H.restriction (hD.subset hd) hD hd).ancilla P).mapState ψ)

theorem MarkedEndOutput.seam_marginal (hK : K⊆VB) (hC : g.C⊆ret)
    (free : Disjoint (xs.regionSites (g.eL.map '' VL)) (xs.regionSites (g.eR.map '' VB)))
    {OW ann : Set O} (hbW : e.map '' WB⊆OW) (hband : e.map '' bridgeOverlap g⊆ann) (η : os.RegionState OW)
    {D : Set E} (hD : Bornology.IsBounded D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) (hW : InjOn ls.map WL) (hWD : ls.map '' WL⊆D)
    (Φ : QChannel (xs.RegionBasis g.B) (xs.RegionBasis g.B × xs.RegionBasis g.C))
    (outcome : MarkedEndOutput g free outK hD P ψ hW hWD ((e.pullback hbW).mapState η) Φ) :
    SeamMarginal hD P ψ os η (e.map '' K) (e.map '' VB) ann (xs.map '' outK) := by
  obtain ⟨ac,op,split⟩ := cut_factor_labels g e K hC
  obtain ⟨hi,hd,raw⟩ := MarkedEndOutput.retained_on_original g hK free hC e hbW η hD P ψ hW hWD Φ outcome
  have phys := raw.trans (capPhysicalReadout xs hi _ P hD hd ψ)
  obtain ⟨ht,head,pass,co⟩ := cap_output_blocks (P:=P) (s:=xs) (hi:=hi) (hb:=hD.subset hd) (q:=retained_parts g free hC (image_mono hK))
  rw [co] at phys
  let hs : oldA⊆oldK := os.regionSites_mono (image_mono (inter_subset_left (s:=K) (t:=g.eR.map ⁻¹' g.C)))
  let hw : e.map '' K⊆OW := (image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW
  let inp : QState (Basis os.localBasis oldA×Basis os.localBasis (oldK \ oldA)) := relabel (seamSplit os.localBasis oldK oldA hs)
    ((os.restriction hw).mapState η)
  let left := ((FiniteEmbeddedWitness.toSource ls hW hD hWD).ancilla P).mapState ψ
  let ch := (fromVisibleLeft Φ (relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P left))).comp (QChannel.reindex ac)
  have eq : relabel (Equiv.prodCongr (Equiv.refl _) op) ((amplifyLeft ch).mapState inp)=
      relabel ((passive_last H.siteBasis P ht).trans (Equiv.prodCongr head pass))
        (((H.restriction (hD.subset hd) hD hd).ancilla P).mapState ψ) := by
    apply Eq.trans _ phys
    trans (amplifyLeft (fromVisibleLeft Φ (relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P left)))).mapState
      (relabel (Equiv.prodCongr ac op) inp)
    · apply QState.ext
      ext ⟨p,z⟩ ⟨q,w⟩
      rfl
    · apply congrArg (amplifyLeft _).mapState
      exact congrArg (fun i => relabel i ((os.restriction hw).mapState η)) split.symm
  have hJ : g.eR.map '' (K \ M)=ret \ g.C := by rw [Set.image_sdiff g.eR.injective,cutActive_image g K hC]
  have hD₁ : oldK \ oldA=os.regionSites (e.map '' (K \ M)) := by rw [Set.image_sdiff e.injective,os.regionSites_sdiff]
  have inn : InjOn os.map (e.map '' K) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg e.map (g.eR.injective (hi (Or.inr (mem_image_of_mem _ hx)) (Or.inr (mem_image_of_mem _ hy)) (by
      rw [g.eR.physical,g.eR.physical,←e.physical,←e.physical]; exact he)))
  refine ⟨oldA,hs,(active_sites_in_signed g e hK).trans (os.regionSites_mono hband),hw,hd,_,ht,
    (QChannel.reindex head.symm).comp ch,op.trans pass.symm,image_mono hK,inn,?_,?_,?_⟩
  · rw [←hJ,hD₁,embedded_site_labels g.eR,embedded_site_labels e]
  · intro i
    obtain ⟨j,hlabel,hj⟩ := input_passive_labels g e K hC hs ac op split (nonempty_shared_of_state inp).some i
    let hp := nonempty_shared_of_state (relabel (passive_last H.siteBasis P ht)
      (((H.restriction (hD.subset hd) hD hd).ancilla P).mapState ψ))
    have mem : j.val.val.1∈physicalPassive xs (xs.regionSites (ret \ g.C)) := Finset.mem_image_of_mem _ j.property
    refine ⟨hlabel ▸ mem,fun b => ?_⟩
    have z := output_passive_labels (s:=xs) (hi:=hi) (hb:=hD.subset hd) (q:=retained_parts g free hC (image_mono hK)) (P:=P) ht head pass co hp.some j (pass.symm (op b))
    rw [Equiv.apply_symm_apply] at z
    apply eq_of_heq
    apply HEq.trans _ ((heq_of_eq z.symm).trans (hj b))
    exact congr_arg_heq (pass.symm (op b)) (Subtype.ext hlabel.symm)
  · exact reindex_attached_blocks ch inp _ op head pass _ eq

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.MarkedEndOutput.seam_marginal do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
