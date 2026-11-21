import ExtendibilityPaper.SectionNine.MergingPhysicalReadout
import ExtendibilityPaper.SectionNine.MergingCopies

/-!
# The physical readouts on the bridge sheets, and in a larger host

Two specializations of `merges_of_physical_readouts`.

The selected sheet and the passive old sites are the ones of `merging_sheet`:
at a physical site covered by several occurrences the tube copy is preferred
to the annulus copy and the annulus copy to the seam copy, and `K` consists of
the sites of `B` outside the holes, the tube and the seam. The old copy of
`B' = B ∩ p(tube)` is therefore traced out and its tube copy kept, and all
occurrences over `D` and `E` are traced out. Injectivity and the image of the
selected sheet are no longer hypotheses; they follow from injectivity of the
site map on the three pieces, from `holes \ p(tube ∪ annuli) ⊆ E` and from
`C ⊆ p(tube)`.

The glued readouts are stated on the attachment performed inside `BE`. The
second part shows that they equal the same readouts of the attachment performed
in any larger host that retains more old sites, in the presence of any
spectator. This is the statement that the gluing channel acts within `BE`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.StandardMerging
open MarkovTensor FiniteSystem Matrix LocalPurifiabilityEntropy

variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {Ω' : Type*} [DecidableEq Ω'] (p : Ω' → Ω)
variable {B C D E L₀ S holes : Finset Ω} {W tube annuli seam : Finset Ω'}

/-! ### The glued readouts in a larger host -/

/-- Tracing retained old sites before a readout that does not use them gives
the readout from the larger retained set. -/
theorem occReadout_comp_restriction {L₁ : Finset Ω} (hL₀₁ : L₀ ⊆ L₁)
    {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L) :
    (occReadout H p hV hL inj img hd).comp
        ((restriction (H := H) hL₀₁).ancilla (Basis (fun j => H (p j)) W)) =
      occReadout H p hV (hL.trans hL₀₁) inj img hd := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_occReadout H p hV hL inj img hd)
    (isMarginal_ancilla (D := Basis (fun j => H (p j)) W)
      (isMarginal_restriction (H := H) hL₀₁))).eq_of
    (isMarginal_occReadout H p hV (hL.trans hL₀₁) inj img hd)
  · intro x
    rfl
  · intro x x'
    constructor
    · rintro ⟨off,on,occ⟩
      refine ⟨fun i hi => ?_,occ⟩
      by_cases h : i.1 ∈ L₀
      · exact on ⟨i.1,h⟩ hi
      · exact off i h
    · rintro ⟨old,occ⟩
      exact ⟨fun i hi => old i fun h => hi (hL h),fun i hi => old ⟨i.1,hL₀₁ i.2⟩ hi,occ⟩

/-- The gluing channel acts within the window. A readout of the attachment
performed on the window, applied to the window marginal of a state on a
larger host with an arbitrary spectator, equals the same readout of the
attachment performed on the whole host with more old sites retained. -/
theorem occReadout_window_eq_host {Old Window L₁ : Finset Ω} (hSL₁ : Disjoint S L₁)
    (hL₀₁ : L₀ ⊆ L₁) (hbig : S ∪ L₁ ⊆ Old) (hsmall : S ∪ L₀ ⊆ Window) (hwin : Window ⊆ Old)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L)
    (P : Type*) [Fintype P] [DecidableEq P] (ρ : QState (P × Basis H Old)) :
    ((occReadout H p hV hL inj img hd).ancilla P).mapState
      (((attachOn H (hSL₁.mono_right hL₀₁) hsmall attach).ancilla P).mapState
        (((restriction (H := H) hwin).ancilla P).mapState ρ)) =
    ((occReadout H p hV (hL.trans hL₀₁) inj img hd).ancilla P).mapState
      (((attachOn H hSL₁ hbig attach).ancilla P).mapState ρ) := by
  rw [attachOn_local_ancilla H hSL₁ hL₀₁ hbig hsmall hwin attach P ρ,
    ← QChannel.mapState_ancilla_comp,occReadout_comp_restriction H p hL₀₁ hV hL inj img hd]

/-! ### The sheets of the bridge -/

/-- Site-level content of the choice of copies: the passive old sites lie in
`B`, and the selected sheet lies in the bridge, is injective, and covers
exactly the rest of `B` together with `C`. -/
theorem bridge_sheet_data (injT : Set.InjOn p (tube : Set Ω'))
    (injA : Set.InjOn p (annuli : Set Ω')) (injS : Set.InjOn p (seam : Set Ω'))
    (hBE : Disjoint B E) (hholes : holes \ (tube.image p ∪ annuli.image p) ⊆ E)
    (hCT : C ⊆ tube.image p) (hW : tube ∪ annuli ∪ seam ⊆ W) :
    passive B holes (tube.image p) (seam.image p) ⊆ B ∧
    selectedCopies p tube annuli seam
      ((B \ passive B holes (tube.image p) (seam.image p)) ∪ C) ⊆ W ∧
    Set.InjOn p (selectedCopies p tube annuli seam
      ((B \ passive B holes (tube.image p) (seam.image p)) ∪ C) : Set Ω') ∧
    (selectedCopies p tube annuli seam
      ((B \ passive B holes (tube.image p) (seam.image p)) ∪ C)).image p =
      (B \ passive B holes (tube.image p) (seam.image p)) ∪ C := by
  obtain ⟨hK,-,hV,inj,img⟩ := merging_sheet p injT injA injS hBE hholes hCT
  exact ⟨hK,hV.trans hW,inj,img⟩

/-- Theorem 9.16 from the two physical readouts, with the copies chosen as in
the manuscript: tube before annuli before seam, and the old copy only on the
passive sites of `B`. -/
theorem merges_of_bridge_sheets {A : Type*} [Fintype A] [DecidableEq A]
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (σ : QState (Basis H B × (Basis H C × (Basis H D × Basis H E))))
    (ψ : QState (A × (Basis H B × (Basis H C × (Basis H D × Basis H E)))))
    (pure : IsPure ψ) (marginal : partialTraceLeft ψ.val = σ.val)
    (injT : Set.InjOn p (tube : Set Ω')) (injA : Set.InjOn p (annuli : Set Ω'))
    (injS : Set.InjOn p (seam : Set Ω'))
    (hholes : holes \ (tube.image p ∪ annuli.image p) ⊆ E) (hCT : C ⊆ tube.image p)
    (hW : tube ∪ annuli ∪ seam ⊆ W)
    (hKL : passive B holes (tube.image p) (seam.image p) ⊆ L₀)
    (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {VX : Finset Ω'} {LX : Finset Ω}
    (hVX : selectedCopies p tube annuli seam
      ((B \ passive B holes (tube.image p) (seam.image p)) ∪ C) ⊆ VX)
    (hXW : VX ⊆ W) (injX : Set.InjOn p (VX : Set Ω'))
    (hKX : passive B holes (tube.image p) (seam.image p) ⊆ LX) (hLX : LX ⊆ L₀)
    (hdX : Disjoint (VX.image p) LX) (hXU : VX.image p ∪ LX ⊆ B ∪ (C ∪ (D ∪ E)))
    {VZ : Finset Ω'} {LZ : Finset Ω}
    (hVZ : ∀ j ∈ selectedCopies p tube annuli seam
      ((B \ passive B holes (tube.image p) (seam.image p)) ∪ C), p j ∈ B → j ∈ VZ)
    (hZW : VZ ⊆ W) (injZ : Set.InjOn p (VZ : Set Ω'))
    (hKZ : passive B holes (tube.image p) (seam.image p) ⊆ LZ) (hLZ : LZ ⊆ L₀)
    (hdZ : Disjoint (VZ.image p) LZ) (hZU : VZ.image p ∪ LZ ⊆ B ∪ (C ∪ (D ∪ E)))
    (SX : Set (QState (Basis H (VX.image p ∪ LX))))
    (SZ : Set (QState (A × Basis H (VZ.image p ∪ LZ))))
    (ballUnique : SX.Subsingleton) (annulusUnique : SZ.Subsingleton)
    (gluedBall : (occReadout H p hXW hLX injX rfl hdX).mapState
      ((attachWindow H p (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hSL hbig attach).mapState (readBE.mapState σ)) ∈ SX)
    (referenceBall : (referenceReadout H hB hC hDE hXU).mapState σ ∈ SX)
    (gluedAnnulus : ((occReadout H p hZW hLZ injZ rfl hdZ).ancilla A).mapState
      (((attachWindow H p (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hSL hbig attach).ancilla A).mapState ((readBE.ancilla A).mapState ψ)) ∈ SZ)
    (referenceAnnulus : ((referenceReadout H hB hC hDE hZU).ancilla A).mapState ψ ∈ SZ) :
    Merges σ (mergingChannel H (fun j => H (p j))
      (bridge_sheet_data p injT injA injS
        (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hholes hCT hW).1
      (hB.mono_right Finset.subset_union_left)
      (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
      (hSL.mono_right hKL) ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig)
      attach
      (bridge_sheet_data p injT injA injS
        (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hholes hCT hW).2.1
      (sheetLabels H p
        (bridge_sheet_data p injT injA injS
          (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
          hholes hCT hW).2.2.1
        (bridge_sheet_data p injT injA injS
          (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
          hholes hCT hW).2.2.2)) :=
  merges_of_physical_readouts H p hB hC hDE σ ψ pure marginal _ hKL hSL hbig attach _ _ _
    hVX hXW injX hKX hLX hdX hXU hVZ hZW injZ hKZ hLZ hdZ hZU SX SZ ballUnique annulusUnique
    gluedBall referenceBall gluedAnnulus referenceAnnulus

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.occReadout_comp_restriction,
      ``ExtendibilityPaper.SectionNine.StandardMerging.occReadout_window_eq_host,
      ``ExtendibilityPaper.SectionNine.StandardMerging.bridge_sheet_data,
      ``ExtendibilityPaper.SectionNine.StandardMerging.merges_of_bridge_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
