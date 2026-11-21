import ExtendibilityPaper.SectionNine.MergingPhysicalFiberSpectator
import ExtendibilityPaper.SectionNine.ReversePhysicalCapReference

/-!
# The physical register of the glued material and its native gluing channel

Section 8 glues two parents in a common source `s`. Its output is a state on
the visible occurrences of `s`, written in the four blocks `A₀`, `B`, `C`, `D₀`
of a `Placement`: the left parent away from the seam, the two halves of the
seam, and the right parent away from the seam. When the right parent
determines the channel, the output is `Φ ⊗ id` applied to the left visible
state, with `Φ` acting on `B` and producing `B`, `C`, `D₀`.

In the merging theorem the left parent is the physical host. Its visible
occurrences are then labeled injectively by physical sites, and the left
visible state is a pullback of the physical purification. This file turns the
Section 8 formula into the form used by the merging channel:

* the occurrences are those of the actual glued source, with the actual site
  map `siteOf`. Occurrences on different sheets over the same physical site
  are different elements, and nothing identifies them;
* the old sites are the physical labels `S` of `B` and `L` of `A₀`;
* `gluedAttach` is `Φ` read from the physical sites of `B` to the occurrences
  of `B ∪ C ∪ D₀`;
* `gluedRegister` identifies the visible register of `s` with the bridge
  occurrences together with the retained old sites `L`;
* `glued_visible_eq_attachOn`: in this register the Section 8 output is
  `attachOn`, that is `gluedAttach` on `S` and the identity on `L`.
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

/-! ### A channel beside a spectator, in two groupings -/

section Tensor
variable {Z X₁ X₂ X₁' X₂' Y Y' Lp : Type*} [Fintype Z] [DecidableEq Z] [Fintype X₁]
  [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X₁'] [DecidableEq X₁']
  [Fintype X₂'] [DecidableEq X₂'] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Lp] [DecidableEq Lp]

theorem relabel_trans_local (e₁ : X₁ ≃ X₂) (e₂ : X₂ ≃ Y) (ρ : QState X₁) :
    relabel (e₁.trans e₂) ρ = relabel e₂ (relabel e₁ ρ) :=
  QState.ext rfl

/-- Relabeling the spectator commutes with any channel on the other factor. -/
theorem ancilla_reindex_left (T : QChannel X₁ X₂) (e : Y ≃ Y') (η : QState (Y × X₁)) :
    (T.ancilla Y').mapState (relabel (Equiv.prodCongr e (Equiv.refl X₁)) η) =
      relabel (Equiv.prodCongr e (Equiv.refl X₂)) ((T.ancilla Y).mapState η) := by
  apply QState.ext
  ext ⟨y,x⟩ ⟨y',x'⟩
  rfl

/-- Move a right spectator next to a left one, relabeling the active factor. -/
def spectatorIn (Z Lp : Type*) (a : X₁' ≃ X₁) : Z × (X₁' × Lp) ≃ (Z × Lp) × X₁ where
  toFun x := ((x.1,x.2.2),a x.2.1)
  invFun y := (y.1.1,(a.symm y.2,y.1.2))
  left_inv x := by simp
  right_inv y := by simp

/-- Move the spectator back to the right, relabeling the active factor. -/
def spectatorOut (Z Lp : Type*) (b : X₂ ≃ X₂') : (Z × Lp) × X₂ ≃ Z × (X₂' × Lp) where
  toFun y := (y.1.1,(b y.2,y.1.2))
  invFun x := ((x.1,x.2.2),b.symm x.2.1)
  left_inv y := by simp
  right_inv x := by simp

/-- A channel acting beside the joint spectator `Z × Lp` is, after regrouping,
the relabeled channel amplified by `Lp` beside the spectator `Z`. -/
theorem ancilla_conj (T : QChannel X₁ X₂) (a : X₁' ≃ X₁) (b : X₂ ≃ X₂')
    (η : QState (Z × (X₁' × Lp))) :
    relabel (spectatorOut Z Lp b)
        ((T.ancilla (Z × Lp)).mapState (relabel (spectatorIn Z Lp a) η)) =
      ((amplifyLeft (C := Lp)
        ((QChannel.reindex b).comp (T.comp (QChannel.reindex a)))).ancilla Z).mapState η := by
  apply QState.ext
  ext ⟨z,x,l⟩ ⟨z',x',l'⟩
  rfl

end Tensor

section Labels
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*)
variable {Ω' : Type*} [DecidableEq Ω'] (p : Ω' → Ω)

omit [DecidableEq Ω'] in
theorem occLabels_symm_apply {V : Finset Ω'} {T : Finset Ω} (h : Set.InjOn p (V : Set Ω'))
    (he : V.image p = T) (c : Basis H T) {j : Ω'} (hj : j ∈ V) (hT : p j ∈ T) :
    (occLabels H p h he).symm c ⟨j,hj⟩ = c ⟨p j,hT⟩ := by
  have key := occLabels_apply H p h he ((occLabels H p h he).symm c) hj hT
  rw [Equiv.apply_symm_apply] at key
  exact key.symm

end Labels

/-! ### Occurrences and their physical sites -/

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}

section Sites
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Source H X)

/-- The physical site of an occurrence. -/
abbrev siteOf (k : s.Occurrence) : H.Site := k.val.1

/-- On a region where the source is injective, distinct occurrences have
distinct physical sites. -/
theorem siteOf_injOn {K : Set X} (hK : InjOn s.map K) :
    Set.InjOn (siteOf s) (s.regionSites K : Set s.Occurrence) := by
  intro k hk k' hk' h
  have mk := (s.mem_regionSites K k).mp (Finset.mem_coe.mp hk)
  have mk' := (s.mem_regionSites K k').mp (Finset.mem_coe.mp hk')
  have pos : s.map k.val.2 = s.map k'.val.2 :=
    k.property.trans ((congrArg H.position h).trans k'.property.symm)
  exact Subtype.ext (Prod.ext h (hK mk mk' pos))

/-- The physical sites of the image of a region are the sites of its
occurrences. -/
theorem image_siteOf (K : Set X) (hb : Bornology.IsBounded (s.map '' K)) :
    (s.regionSites K).image (siteOf s) = H.regionSites (s.map '' K) hb := by
  ext i
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact (H.mem_regionSites _ _ _).mpr ⟨k.val.2,(s.mem_regionSites _ k).mp hk,k.property⟩
  · intro h
    obtain ⟨x,hx,hxi⟩ := (H.mem_regionSites _ _ _).mp h
    exact Finset.mem_image.mpr ⟨⟨(i,x),hxi⟩,(s.mem_regionSites _ _).mpr hx,rfl⟩

end Sites

/-! ### The blocks of a placement with a physical left parent -/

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

theorem left_sites : s.regionSites CL = A₀ ∪ Bₛ := by
  ext i
  have hB := @g.B_visible i.val.2
  simp only [Finset.mem_union,Source.mem_regionSites,Set.mem_sdiff]
  tauto

theorem glued_injB (hC : InjOn s.map CL) : Set.InjOn (siteOf s) (Bₛ : Set s.Occurrence) :=
  (siteOf_injOn s hC).mono fun k hk =>
    Finset.mem_coe.mpr ((s.mem_regionSites _ k).mpr
      (g.B_visible ((s.mem_regionSites _ k).mp (Finset.mem_coe.mp hk))))

theorem glued_injA (hC : InjOn s.map CL) : Set.InjOn (siteOf s) (A₀ : Set s.Occurrence) :=
  (siteOf_injOn s hC).mono fun k hk =>
    Finset.mem_coe.mpr ((s.mem_regionSites _ k).mpr
      ((s.mem_regionSites _ k).mp (Finset.mem_coe.mp hk)).1)

/-- The physical sites of the seam half and of the rest of the left parent
are disjoint, because the left parent is physically embedded. -/
theorem glued_sites_disjoint (hC : InjOn s.map CL) {S L : Finset H.Site}
    (hS : (Bₛ).image (siteOf s) = S) (hL : (A₀).image (siteOf s) = L) : Disjoint S L := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hS.symm ▸ hi)
  obtain ⟨k',hk',eq⟩ := Finset.mem_image.mp (hL.symm ▸ hj)
  have mk := (s.mem_regionSites _ k).mp hk
  have mk' := (s.mem_regionSites _ k').mp hk'
  have same : k' = k := siteOf_injOn s hC
    (Finset.mem_coe.mpr ((s.mem_regionSites _ k').mpr mk'.1))
    (Finset.mem_coe.mpr ((s.mem_regionSites _ k).mpr (g.B_visible mk))) eq
  exact mk'.2 (same ▸ mk)

/-- The physical sites of the left visible region are those of its two
blocks. -/
theorem glued_sites_eq (hb : Bornology.IsBounded (s.map '' CL)) {S L : Finset H.Site}
    (hS : (Bₛ).image (siteOf s) = S) (hL : (A₀).image (siteOf s) = L) :
    H.regionSites (s.map '' CL) hb = S ∪ L := by
  rw [← image_siteOf s CL hb,left_sites g,Finset.image_union,hS,hL,Finset.union_comm]

theorem glued_sites_window {D : Set E} (hD : Bornology.IsBounded D) (hCD : s.map '' CL ⊆ D)
    {S L : Finset H.Site} (hS : (Bₛ).image (siteOf s) = S) (hL : (A₀).image (siteOf s) = L) :
    S ∪ L ⊆ H.regionSites D hD := by
  rw [← glued_sites_eq g (hD.subset hCD) hS hL]
  exact H.regionSites_mono (hD.subset hCD) hD hCD

/-- Join the three output blocks of the gluing channel into the occurrences
of the bridge register. -/
def joinBCD : Basis K Bₛ × Basis K Cₛ × Basis K D₀ ≃ Basis K (Bₛ ∪ (Cₛ ∪ D₀)) :=
  (Equiv.prodCongr (Equiv.refl _) (unionSplit (g.visible_parts noSeam).right).symm).trans
    (unionSplit (g.visible_parts noSeam).middle).symm

/-- The native gluing channel read from the physical sites of the seam half
to the occurrences of the bridge register. -/
def gluedAttach (hC : InjOn s.map CL) {S : Finset H.Site} (hS : (Bₛ).image (siteOf s) = S)
    (Φ : QChannel (Basis K Bₛ) (Basis K Bₛ × Basis K Cₛ × Basis K D₀)) :
    QChannel (Basis H.siteBasis S) (Basis K (Bₛ ∪ (Cₛ ∪ D₀))) :=
  (QChannel.reindex (joinBCD g noSeam)).comp
    (Φ.comp (QChannel.reindex (occLabels H.siteBasis (siteOf s) (glued_injB g hC) hS).symm))

/-- The physical register of the glued visible material: the occurrences of
the bridge register together with the physical sites of the rest of the left
parent. -/
def gluedRegister (hC : InjOn s.map CL) {L : Finset H.Site}
    (hL : (A₀).image (siteOf s) = L) (Z : Type*) :
    Z × s.RegionBasis V ≃ Z × (Basis K (Bₛ ∪ (Cₛ ∪ D₀)) × Basis H.siteBasis L) :=
  (g.visibleCoordinatesWith noSeam Z).trans
    ((Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Z)
        (occLabels H.siteBasis (siteOf s) (glued_injA g hC) hL)) (Equiv.refl _)).trans
      (spectatorOut Z (Basis H.siteBasis L) (joinBCD g noSeam)))

/-- The pullback of a physical state to the left visible occurrences, in the
two blocks with the block away from the seam on physical labels, is the
restriction of the physical state to the two sets of sites. -/
theorem leftCoordinates_toSource (hC : InjOn s.map CL) {D : Set E}
    (hD : Bornology.IsBounded D) (hCD : s.map '' CL ⊆ D) {S L : Finset H.Site}
    (hS : (Bₛ).image (siteOf s) = S) (hL : (A₀).image (siteOf s) = L)
    (Z : Type*) [Fintype Z] [DecidableEq Z] :
    (QChannel.reindex ((g.leftCoordinatesWith Z).trans
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Z)
          (occLabels H.siteBasis (siteOf s) (glued_injA g hC) hL)) (Equiv.refl _)))).comp
      ((toSource s hC hD hCD).ancilla Z) =
    (QChannel.reindex (spectatorIn Z (Basis H.siteBasis L)
        (occLabels H.siteBasis (siteOf s) (glued_injB g hC) hS).symm)).comp
      (((QChannel.reindex (unionSplit (glued_sites_disjoint g hC hS hL))).comp
        (restriction (H := H.siteBasis) (glued_sites_window g hD hCD hS hL))).ancilla Z) := by
  have eqSites := glued_sites_eq g (hD.subset hCD) hS hL
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_reindex _)
    (isMarginal_ancilla (D := Z)
      (isMarginal_comp (isMarginal_reindex (basisEquiv s hC (hD.subset hCD)).symm)
        (isMarginal_restriction (H := H.siteBasis)
          (H.regionSites_mono (hD.subset hCD) hD hCD))))).eq_of
    (isMarginal_comp (isMarginal_reindex _)
      (isMarginal_ancilla (D := Z)
        (isMarginal_comp (isMarginal_reindex (unionSplit (glued_sites_disjoint g hC hS hL)))
          (isMarginal_restriction (H := H.siteBasis) (glued_sites_window g hD hCD hS hL)))))
  · rintro ⟨z,y⟩
    let y₀ : H.RegionBasis (s.map '' CL) (hD.subset hCD) :=
      fun i => y ⟨i.1,H.regionSites_mono (hD.subset hCD) hD hCD i.2⟩
    have inA {k : s.Occurrence} (hk : k ∈ A₀) : k ∈ s.regionSites CL := by
      rw [left_sites g]; exact Finset.mem_union_left _ hk
    have inB {k : s.Occurrence} (hk : k ∈ Bₛ) : k ∈ s.regionSites CL := by
      rw [left_sites g]; exact Finset.mem_union_right _ hk
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext ⟨i,hi⟩
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hL.symm ▸ hi)
      exact (occLabels_apply H.siteBasis (siteOf s) (glued_injA g hC) hL
        (fun i : A₀ => (basisEquiv s hC (hD.subset hCD)).symm y₀ ⟨i.1,inA i.2⟩) hk hi).trans
        (basisEquiv_symm_apply s hC (hD.subset hCD) y₀ ⟨k,inA hk⟩)
    · funext ⟨k,hk⟩
      exact (basisEquiv_symm_apply s hC (hD.subset hCD) y₀ ⟨k,inB hk⟩).trans
        (occLabels_symm_apply H.siteBasis (siteOf s) (glued_injB g hC) hS
          (fun i : S => y ⟨i.1,glued_sites_window g hD hCD hS hL (Finset.mem_union_left _ i.2)⟩)
          hk (hS ▸ Finset.mem_image_of_mem _ hk)).symm
  · rintro ⟨z,y⟩ ⟨z',y'⟩
    constructor
    · rintro ⟨⟨h,-⟩,-⟩
      exact ⟨⟨fun i hi => h i fun k => hi (eqSites ▸ k),trivial⟩,trivial⟩
    · rintro ⟨⟨h,-⟩,-⟩
      exact ⟨⟨fun i hi => h i fun k => hi (eqSites.symm ▸ k),trivial⟩,trivial⟩

/-- **The native gluing channel is the attachment.** If the Section 8 output
`τ` is the channel `Φ` on the seam half applied to the left visible state,
and the left visible state is the pullback of a physical state `ψ`, then in
the physical register `τ` is `gluedAttach` on the sites `S` of the seam half,
extended by the identity on the retained sites `L` and on the spectator. -/
theorem glued_visible_eq_attachOn (hC : InjOn s.map CL) {D : Set E}
    (hD : Bornology.IsBounded D) (hCD : s.map '' CL ⊆ D) {S L : Finset H.Site}
    (hS : (Bₛ).image (siteOf s) = S) (hL : (A₀).image (siteOf s) = L)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis D hD))
    (Φ : QChannel (Basis K Bₛ) (Basis K Bₛ × Basis K Cₛ × Basis K D₀))
    (τ : QState (Z × s.RegionBasis V))
    (formula : relabel (g.visibleCoordinatesWith noSeam Z) τ =
      (Φ.ancilla (Z × Basis K A₀)).mapState (relabel (g.leftCoordinatesWith Z)
        (((toSource s hC hD hCD).ancilla Z).mapState ψ))) :
    relabel (gluedRegister g noSeam hC hL Z) τ =
      ((attachOn H.siteBasis (glued_sites_disjoint g hC hS hL)
        (glued_sites_window g hD hCD hS hL) (gluedAttach g noSeam hC hS Φ)).ancilla Z).mapState
          ψ := by
  have coords := congrArg (fun T : QChannel _ _ => T.mapState ψ)
    (leftCoordinates_toSource g hC hD hCD hS hL Z)
  change relabel (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Z)
      (occLabels H.siteBasis (siteOf s) (glued_injA g hC) hL)) (Equiv.refl _))
      (relabel (g.leftCoordinatesWith Z) (((toSource s hC hD hCD).ancilla Z).mapState ψ)) =
    relabel (spectatorIn Z (Basis H.siteBasis L)
        (occLabels H.siteBasis (siteOf s) (glued_injB g hC) hS).symm)
      ((((QChannel.reindex (unionSplit (glued_sites_disjoint g hC hS hL))).comp
        (restriction (H := H.siteBasis) (glued_sites_window g hD hCD hS hL))).ancilla Z).mapState
          ψ) at coords
  unfold gluedRegister
  rw [relabel_trans_local,relabel_trans_local,formula,
    ← ancilla_reindex_left,coords,ancilla_conj]
  rfl

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ancilla_conj,
      ``ExtendibilityPaper.SectionNine.StandardMerging.siteOf_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.leftCoordinates_toSource,
      ``ExtendibilityPaper.SectionNine.StandardMerging.glued_visible_eq_attachOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
