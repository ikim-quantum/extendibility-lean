import ExtendibilityPaper.SectionNine.MergingGluedOccurrence

/-!
# Reading an embedded sheet of the glued material in the physical register

A region `M` of the glued source on which the source map is injective is one
physical sheet. Upstream comparisons, in particular
`ReversePhysical.host_marginal_on_marked` for the relative annulus, identify
the restriction of the glued state to such a sheet with the pullback of the
physical purification. Here that statement is transported to the physical
register of `gluedRegister`:

* the sheet meets the bridge register in the occurrences `sheetOccurrences`
  and the retained left parent in the occurrences `sheetOld`, read on their
  physical sites;
* reading these from the physical register is restriction of the glued state
  to the sheet followed by its site labels (`occReadout_gluedRegister`);
* pulling a physical state back to the sheet and labeling by sites is plain
  restriction (`labels_toSource`).

Consequently the sheet readout of the attachment equals the restriction of the
physical purification (`glued_sheet_readout`). No occurrences are identified
by position: the two sets are subsets of the occurrences of the one sheet,
on which the site map is injective.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}

/-- Pulling a physical state back to an injective region and labeling its
occurrences by their sites is restriction to those sites. -/
theorem labels_toSource {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
    {M : Set X} (hM : InjOn s.map M) {D : Set E} (hD : Bornology.IsBounded D)
    (hMD : s.map '' M ⊆ D) {T : Finset H.Site} (img : (s.regionSites M).image (siteOf s) = T)
    (hT : T ⊆ H.regionSites D hD) :
    (QChannel.reindex (occLabels H.siteBasis (siteOf s) (siteOf_injOn s hM) img)).comp
        (toSource s hM hD hMD) = restriction (H := H.siteBasis) hT := by
  have eqSites : H.regionSites (s.map '' M) (hD.subset hMD) = T :=
    (image_siteOf s M (hD.subset hMD)).symm.trans img
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_reindex _)
    (isMarginal_comp (isMarginal_reindex (basisEquiv s hM (hD.subset hMD)).symm)
      (isMarginal_restriction (H := H.siteBasis)
        (H.regionSites_mono (hD.subset hMD) hD hMD)))).eq_of (isMarginal_restriction hT)
  · intro y
    let y₀ : H.RegionBasis (s.map '' M) (hD.subset hMD) :=
      fun i => y ⟨i.1,H.regionSites_mono (hD.subset hMD) hD hMD i.2⟩
    funext ⟨i,hi⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (img.symm ▸ hi)
    exact (occLabels_apply H.siteBasis (siteOf s) (siteOf_injOn s hM) img
      ((basisEquiv s hM (hD.subset hMD)).symm y₀) hk hi).trans
      (basisEquiv_symm_apply s hM (hD.subset hMD) y₀ ⟨k,hk⟩)
  · intro y y'
    constructor
    · rintro ⟨⟨h,-⟩,-⟩ i hi
      exact h i fun k => hi (eqSites ▸ k)
    · intro h
      exact ⟨⟨fun i hi => h i fun k => hi (eqSites.symm ▸ k),trivial⟩,trivial⟩

variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "A₀" => s.regionSites (CL \ g.B)
local notation "D₀" => s.regionSites (CR \ g.C)
local notation "Bₛ" => s.regionSites g.B
local notation "Cₛ" => s.regionSites g.C
local notation "K" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

include noSeam in
theorem bridge_register_subset : Bₛ ∪ (Cₛ ∪ D₀) ⊆ s.regionSites V := by
  rw [(g.visible_parts noSeam).sites]
  exact Finset.subset_union_right

include noSeam in
theorem old_register_subset : A₀ ⊆ s.regionSites V := by
  rw [(g.visible_parts noSeam).sites]
  exact Finset.subset_union_left

/-- The physical register in coordinates: each bridge occurrence and each
retained old site reads the visible configuration at its own occurrence. -/
theorem gluedRegister_apply (hC : InjOn s.map CL) {L : Finset H.Site}
    (hL : (A₀).image (siteOf s) = L) (Z : Type*) (z : Z) (x : s.RegionBasis V) :
    gluedRegister g noSeam hC hL Z (z,x) =
      (z,(fun i : (Bₛ ∪ (Cₛ ∪ D₀) : Finset s.Occurrence) =>
          x ⟨i.1,bridge_register_subset g noSeam i.2⟩),
        occLabels H.siteBasis (siteOf s) (glued_injA g hC) hL
          (fun i : A₀ => x ⟨i.1,old_register_subset g noSeam i.2⟩)) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (unionSplit (g.visible_parts noSeam).middle).symm
    (_,(unionSplit (g.visible_parts noSeam).right).symm (_,_)) = _
  rw [Equiv.symm_apply_eq]
  refine Prod.ext rfl ?_
  exact (Equiv.symm_apply_eq _).mpr rfl

variable (M : Set X)

/-- The occurrences of a sheet that lie in the bridge register. -/
def sheetOccurrences : Finset s.Occurrence :=
  (s.regionSites M).filter (fun k => k ∈ Bₛ ∪ (Cₛ ∪ D₀))

/-- The occurrences of a sheet that lie in the retained left parent. -/
def sheetOld : Finset s.Occurrence := (s.regionSites M).filter (fun k => k ∈ A₀)

theorem sheetOccurrences_subset : sheetOccurrences g M ⊆ Bₛ ∪ (Cₛ ∪ D₀) :=
  fun _ hk => (Finset.mem_filter.mp hk).2

theorem sheetOccurrences_injOn (hM : InjOn s.map M) :
    Set.InjOn (siteOf s) (sheetOccurrences g M : Set s.Occurrence) :=
  (siteOf_injOn s hM).mono fun _ hk =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1

theorem sheetOld_sites_subset {L LZ : Finset H.Site} (hL : (A₀).image (siteOf s) = L)
    (hLZ : (sheetOld g M).image (siteOf s) = LZ) : LZ ⊆ L := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hLZ.symm ▸ hi)
  exact hL ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk).2

include noSeam in
/-- Bridge occurrences and retained occurrences of one sheet have different
sites, because the sheet is injective and the two blocks are disjoint. -/
theorem sheet_sites_disjoint (hM : InjOn s.map M) {LZ : Finset H.Site}
    (hLZ : (sheetOld g M).image (siteOf s) = LZ) :
    Disjoint ((sheetOccurrences g M).image (siteOf s)) LZ := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨k',hk',eq⟩ := Finset.mem_image.mp (hLZ.symm ▸ hj)
  have same : k' = k := siteOf_injOn s hM
    (Finset.mem_coe.mpr (Finset.mem_filter.mp hk').1)
    (Finset.mem_coe.mpr (Finset.mem_filter.mp hk).1) eq
  exact Finset.disjoint_left.mp (g.visible_parts noSeam).left
    (Finset.mem_filter.mp hk').2 (same ▸ (Finset.mem_filter.mp hk).2)

include noSeam in
/-- The sites of a visible sheet are those of its two parts. -/
theorem sheet_sites_eq (hMV : M ⊆ V) {LZ : Finset H.Site}
    (hLZ : (sheetOld g M).image (siteOf s) = LZ) :
    (s.regionSites M).image (siteOf s) = (sheetOccurrences g M).image (siteOf s) ∪ LZ := by
  rw [← hLZ,← Finset.image_union]
  congr 1
  ext k
  have inV : k ∈ s.regionSites M → k ∈ A₀ ∪ (Bₛ ∪ (Cₛ ∪ D₀)) := fun hk =>
    (g.visible_parts noSeam).sites ▸ s.regionSites_mono hMV hk
  simp only [sheetOccurrences,sheetOld,Finset.mem_union,Finset.mem_filter] at inV ⊢
  tauto

include noSeam in
theorem sheet_sites_window (hMV : M ⊆ V) {D : Set E} (hD : Bornology.IsBounded D)
    (hMD : s.map '' M ⊆ D) {LZ : Finset H.Site}
    (hLZ : (sheetOld g M).image (siteOf s) = LZ) :
    (sheetOccurrences g M).image (siteOf s) ∪ LZ ⊆ H.regionSites D hD := by
  rw [← sheet_sites_eq g noSeam M hMV hLZ,image_siteOf s M (hD.subset hMD)]
  exact H.regionSites_mono (hD.subset hMD) hD hMD

/-- Reading a sheet from the physical register is restriction of the visible
register to the sheet followed by its site labels. -/
theorem occReadout_gluedRegister (hC : InjOn s.map CL) {L : Finset H.Site}
    (hL : (A₀).image (siteOf s) = L) (hMV : M ⊆ V) (hM : InjOn s.map M)
    {LZ : Finset H.Site} (hLZ : (sheetOld g M).image (siteOf s) = LZ)
    (Z : Type*) [Fintype Z] [DecidableEq Z] :
    ((occReadout H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
        (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
        (sheet_sites_disjoint g noSeam M hM hLZ)).ancilla Z).comp
      (QChannel.reindex (gluedRegister g noSeam hC hL Z)) =
    ((QChannel.reindex (occLabels H.siteBasis (siteOf s) (siteOf_injOn s hM)
        (sheet_sites_eq g noSeam M hMV hLZ))).comp (s.restriction hMV)).ancilla Z := by
  have sheetMem {k : s.Occurrence} (hk : k ∈ sheetOccurrences g M) : k ∈ s.regionSites M :=
    (Finset.mem_filter.mp hk).1
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_ancilla (D := Z) (isMarginal_occReadout H.siteBasis
      (siteOf s) (sheetOccurrences_subset g M) (sheetOld_sites_subset g M hL hLZ)
      (sheetOccurrences_injOn g M hM) rfl (sheet_sites_disjoint g noSeam M hM hLZ)))
    (isMarginal_reindex (gluedRegister g noSeam hC hL Z))).eq_of
    (isMarginal_ancilla (D := Z) (isMarginal_comp (isMarginal_reindex _)
      (isMarginal_restriction (H := s.localBasis) (s.regionSites_mono hMV))))
  · rintro ⟨z,x⟩
    rw [gluedRegister_apply g noSeam hC hL Z z x]
    refine Prod.ext rfl (funext ?_)
    rintro ⟨i,hi⟩
    rcases Finset.mem_union.mp hi with sheet | old
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp sheet
      exact (occMap_sheet H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
        (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
        (sheet_sites_disjoint g noSeam M hM hLZ) _ hk hi).trans
        (occLabels_apply H.siteBasis (siteOf s) (siteOf_injOn s hM)
          (sheet_sites_eq g noSeam M hMV hLZ)
          (fun k : s.regionSites M => x ⟨k.1,s.regionSites_mono hMV k.2⟩) (sheetMem hk) hi).symm
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hLZ.symm ▸ old)
      have hkA : k ∈ A₀ := (Finset.mem_filter.mp hk).2
      have hkM : k ∈ s.regionSites M := (Finset.mem_filter.mp hk).1
      refine (occMap_old H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
        (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
        (sheet_sites_disjoint g noSeam M hM hLZ) _ old hi).trans ?_
      refine (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
        (fun i : A₀ => x ⟨i.1,old_register_subset g noSeam i.2⟩) hkA
        (sheetOld_sites_subset g M hL hLZ old)).trans ?_
      exact (occLabels_apply H.siteBasis (siteOf s) (siteOf_injOn s hM)
        (sheet_sites_eq g noSeam M hMV hLZ)
        (fun k : s.regionSites M => x ⟨k.1,s.regionSites_mono hMV k.2⟩) hkM hi).symm
  · rintro ⟨z,x⟩ ⟨z',x'⟩
    rw [gluedRegister_apply g noSeam hC hL Z z x,gluedRegister_apply g noSeam hC hL Z z' x']
    constructor
    · rintro ⟨-,old,occ⟩
      refine ⟨fun k out => ?_,trivial⟩
      have cases : k.1 ∈ A₀ ∨ k.1 ∈ Bₛ ∪ (Cₛ ∪ D₀) :=
        Finset.mem_union.mp ((g.visible_parts noSeam).sites ▸ k.2)
      rcases cases with inA | inW
      · have notLZ : siteOf s k.1 ∉ LZ := by
          intro h
          obtain ⟨k',hk',eq⟩ := Finset.mem_image.mp (hLZ.symm ▸ h)
          have same : k' = k.1 := glued_injA g hC
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hk').2) (Finset.mem_coe.mpr inA) eq
          exact out (same ▸ (Finset.mem_filter.mp hk').1)
        have hT : siteOf s k.1 ∈ L := hL ▸ Finset.mem_image_of_mem _ inA
        have h := old ⟨siteOf s k.1,hT⟩ notLZ
        exact (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
          (fun i : A₀ => x ⟨i.1,old_register_subset g noSeam i.2⟩) inA hT).symm.trans
          (h.trans (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
            (fun i : A₀ => x' ⟨i.1,old_register_subset g noSeam i.2⟩) inA hT))
      · exact occ ⟨k.1,inW⟩ fun h => out (sheetMem h)
    · rintro ⟨h,-⟩
      refine ⟨trivial,fun i out => ?_,fun j out => ?_⟩
      · obtain ⟨i,hi⟩ := i
        have mem : i ∈ (A₀).image (siteOf s) := by rw [hL]; exact hi
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
        refine (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
          (fun i : A₀ => x ⟨i.1,old_register_subset g noSeam i.2⟩) hk hi).trans
          (Eq.trans ?_ (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
            (fun i : A₀ => x' ⟨i.1,old_register_subset g noSeam i.2⟩) hk hi).symm)
        refine h ⟨k,old_register_subset g noSeam hk⟩ fun inM => out ?_
        exact hLZ ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨inM,hk⟩)
      · exact h ⟨j.1,bridge_register_subset g noSeam j.2⟩ fun inM =>
          out (Finset.mem_filter.mpr ⟨inM,j.2⟩)

/-- **A physical sheet of the attachment.** If the glued state restricted to
an injective visible sheet is the pullback of the physical purification, then
the readout of that sheet from the physical register is the restriction of the
purification to the sites of the sheet. -/
theorem glued_sheet_readout (hC : InjOn s.map CL) {L : Finset H.Site}
    (hL : (A₀).image (siteOf s) = L) (hMV : M ⊆ V) (hM : InjOn s.map M)
    {D : Set E} (hD : Bornology.IsBounded D) (hMD : s.map '' M ⊆ D)
    {LZ : Finset H.Site} (hLZ : (sheetOld g M).image (siteOf s) = LZ)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis D hD))
    (τ : QState (Z × s.RegionBasis V))
    (sheet : ((s.restriction hMV).ancilla Z).mapState τ =
      ((toSource s hM hD hMD).ancilla Z).mapState ψ) :
    ((occReadout H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
        (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
        (sheet_sites_disjoint g noSeam M hM hLZ)).ancilla Z).mapState
      (relabel (gluedRegister g noSeam hC hL Z) τ) =
    ((restriction (H := H.siteBasis) (sheet_sites_window g noSeam M hMV hD hMD hLZ)).ancilla
      Z).mapState ψ := by
  have read := congrArg (fun T : QChannel _ _ => T.mapState τ)
    (occReadout_gluedRegister g noSeam M hC hL hMV hM hLZ Z)
  have labels := congrArg (fun T : QChannel _ _ => (T.ancilla Z).mapState ψ)
    (labels_toSource s hM hD hMD (sheet_sites_eq g noSeam M hMV hLZ)
      (sheet_sites_window g noSeam M hMV hD hMD hLZ))
  simp only [QChannel.mapState_ancilla_comp] at read labels
  rw [← labels,← sheet]
  exact read

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.labels_toSource,
      ``ExtendibilityPaper.SectionNine.StandardMerging.gluedRegister_apply,
      ``ExtendibilityPaper.SectionNine.StandardMerging.occReadout_gluedRegister,
      ``ExtendibilityPaper.SectionNine.StandardMerging.glued_sheet_readout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
