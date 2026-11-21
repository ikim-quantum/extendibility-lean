import ExtendibilityPaper.SectionNine.MergingPhysicalAnnulusAttachment

/-! # Theorem 9.16: both marginal identities from the attachment and two sheets

The Section 8 gluing of the host with the bridge returns a state `τ` on the
visible occurrences of the glued source, of the form `Φ ⊗ id` applied to the
host state, with `Φ` acting on the seam half `g.B`. This is the conclusion of
`AdmitsBridgeAttachment`. `merges_of_attachment_sheets` turns it into the two
identities of Theorem 9.16 for one explicit channel on `BE`.

The inputs beyond the attachment formula are two injective sheets of the
glued source:

* a ball sheet `MX` whose sites contain `B ∪ C`, on which the glued state
  without the spectator is the pullback of the reference;
* an annulus sheet `MZ` whose old sites are some sites of `BE` together with
  all sites outside `BCDE`, on which the glued state with the spectator is
  the pullback of the host state.

No singleton fiber, readout equation or locality statement is assumed. The
theorem derives them:

* the kept old sites are `Kp`, the old sites of `MX` in `B`; the selected
  occurrences `Vs` are the bridge occurrences of `MX` over `B ∪ C`, and they
  cover `(B \ Kp) ∪ C` exactly once;
* old sites of the host in `C` and `D`, and all other old sites not in
  `L₀ ∪ (Y \ BCDE)`, are traced out before either readout
  (`occReadout_window_eq_host`), so the channel acts on `BE` only;
* bridge occurrences outside `Vs` are traced out by the readouts;
* the spectator is traced for the ball readout only.

The channel is `mergingChannel` of `gluedAttach g noSeam hHost rfl Φ`. It is
determined by `Φ` and the sheets, and by `Merges.on_purification` it
satisfies both identities for every purification of the `BCDE` marginal. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy

section Identity
variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Restriction to the same sites is the identity, also beside a spectator. -/
theorem restriction_refl_ancilla {Y : Finset Ω} (h : Y ⊆ Y) (Z : Type*) [Fintype Z]
    [DecidableEq Z] (ρ : QState (Z × Basis H Y)) :
    ((restriction (H := H) h).ancilla Z).mapState ρ = ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (FiniteSystem.restriction_self (Matrix.bipartiteBlock ρ.val a b)) x) y

/-- Tracing a spectator after a channel beside it is the channel after the trace. -/
theorem traceLeft_ancilla_mapState {A D G : Type*} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] [Fintype G] [DecidableEq G] (Λ : QChannel D G) (ρ : QState (A × D)) :
    (QChannel.traceLeft A G).mapState ((Λ.ancilla A).mapState ρ) =
      Λ.mapState ((QChannel.traceLeft A D).mapState ρ) :=
  QState.ext (FiniteSystem.ancilla_traceLeft Λ ρ.val)

end Identity

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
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
local notation "Loc" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

/-- **Both identities of Theorem 9.16 from the attachment and two sheets.**
`ψ` is a pure state of the spectator `Z` and the host region `Dreg`, and
`B`, `C`, `D`, `E` are disjoint sets of its sites. -/
theorem merges_of_attachment_sheets
    (hHost : InjOn s.map CL) {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hCD : s.map '' CL ⊆ Dreg)
    {B C D E : Finset H.Site}
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ H.regionSites Dreg hD)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
    (pure : IsPure ψ)
    -- the attachment
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (τ : QState (Z × s.RegionBasis V))
    (formula : relabel (g.visibleCoordinatesWith noSeam Z) τ =
      (Φ.ancilla (Z × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z)
        (((toSource s hHost hD hCD).ancilla Z).mapState ψ)))
    -- the seam half lies in `BE`; the old sites kept by some readout are `L₀` and the exterior
    {L₀ : Finset H.Site}
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E) (hL₀ : L₀ ⊆ B ∪ E)
    (old : L₀ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))) ⊆ (A₀).image (siteOf s))
    -- the ball sheet
    {MX : Set X} (hMXV : MX ⊆ V) (hMX : InjOn s.map MX) (hMXD : s.map '' MX ⊆ Dreg)
    (oldX : (sheetOld g MX).image (siteOf s) ⊆ L₀)
    (insideX : (s.regionSites MX).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (coverX : B ∪ C ⊆ (s.regionSites MX).image (siteOf s))
    (coreX : Disjoint C ((sheetOld g MX).image (siteOf s)))
    (ballSheet : (s.restriction hMXV).mapState ((QChannel.traceLeft Z _).mapState τ) =
      (toSource s hMX hD hMXD).mapState ((QChannel.traceLeft Z _).mapState ψ))
    -- the annulus sheet
    {MZ : Set X} (hMZV : MZ ⊆ V) (hMZ : InjOn s.map MZ) (hMZD : s.map '' MZ ⊆ Dreg)
    {LZ : Finset H.Site}
    (oldZ : (sheetOld g MZ).image (siteOf s) =
      LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))))
    (hLZ : LZ ⊆ L₀)
    (insideZ : (sheetOccurrences g MZ).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (annulusSheet : ((s.restriction hMZV).ancilla Z).mapState τ =
      ((toSource s hMZ hD hMZD).ancilla Z).mapState ψ)
    -- the two sheets use the same occurrences over `B`
    (shared : ∀ k ∈ s.regionSites MX, siteOf s k ∈ B → k ∈ s.regionSites MZ) :
    ∃ (Kp : Finset H.Site) (Vs : Finset s.Occurrence) (hK : Kp ⊆ B)
      (hSK : Disjoint ((Bₛ).image (siteOf s)) Kp)
      (hlocal : (Bₛ).image (siteOf s) ∪ Kp ⊆ B ∪ E) (hV : Vs ⊆ Bₛ ∪ (Cₛ ∪ D₀))
      (labels : Basis Loc Vs ≃ Basis H.siteBasis ((B \ Kp) ∪ C)),
      Merges (hostReference H.siteBasis Z hB hC hDE hUY ψ)
        (mergingChannel H.siteBasis Loc hK (hB.mono_right Finset.subset_union_left)
          (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
          hSK hlocal (gluedAttach g noSeam hHost rfl Φ) hV labels) := by
  have hSL : Disjoint ((Bₛ).image (siteOf s)) ((A₀).image (siteOf s)) :=
    glued_sites_disjoint g hHost rfl rfl
  have hwin : (Bₛ).image (siteOf s) ∪ (A₀).image (siteOf s) ⊆ H.regionSites Dreg hD :=
    glued_sites_window g hD hCD rfl rfl
  have sitesX : (s.regionSites MX).image (siteOf s) =
      (sheetOccurrences g MX).image (siteOf s) ∪ (sheetOld g MX).image (siteOf s) :=
    sheet_sites_eq g noSeam MX hMXV rfl
  have dX : Disjoint ((sheetOccurrences g MX).image (siteOf s))
      ((sheetOld g MX).image (siteOf s)) := sheet_sites_disjoint g noSeam MX hMX rfl
  have hXU : (sheetOccurrences g MX).image (siteOf s) ∪ (sheetOld g MX).image (siteOf s) ⊆
      B ∪ (C ∪ (D ∪ E)) := sitesX ▸ insideX
  -- kept sites and selected occurrences
  have hK : (sheetOld g MX).image (siteOf s) ∩ B ⊆ B := Finset.inter_subset_right
  have hKX : (sheetOld g MX).image (siteOf s) ∩ B ⊆ (sheetOld g MX).image (siteOf s) :=
    Finset.inter_subset_left
  have hKL : (sheetOld g MX).image (siteOf s) ∩ B ⊆ L₀ := hKX.trans oldX
  have hSL₀ : Disjoint ((Bₛ).image (siteOf s)) L₀ :=
    hSL.mono_right (Finset.subset_union_left.trans old)
  have hbig : (Bₛ).image (siteOf s) ∪ L₀ ⊆ B ∪ E := Finset.union_subset seam hL₀
  have hSL₁ : Disjoint ((Bₛ).image (siteOf s))
      (L₀ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E))))) := hSL.mono_right old
  have hbigY : (Bₛ).image (siteOf s) ∪ (L₀ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E))))) ⊆
      H.regionSites Dreg hD :=
    (Finset.union_subset_union (Finset.Subset.refl _) old).trans hwin
  have hVsub : (sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C) ⊆
      sheetOccurrences g MX := Finset.filter_subset _ _
  have hVW : (sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C) ⊆ Bₛ ∪ (Cₛ ∪ D₀) :=
    hVsub.trans (sheetOccurrences_subset g MX)
  have injV : Set.InjOn (siteOf s)
      ((sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C) : Set s.Occurrence) :=
    (sheetOccurrences_injOn g MX hMX).mono fun k hk =>
      Finset.mem_coe.mpr (hVsub (Finset.mem_coe.mp hk))
  have imgV : ((sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C)).image (siteOf s) =
      (B \ ((sheetOld g MX).image (siteOf s) ∩ B)) ∪ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨occ,bc⟩ := Finset.mem_filter.mp hk
      rcases Finset.mem_union.mp bc with b | c
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨b,fun kp => ?_⟩)
        exact Finset.disjoint_left.mp dX (Finset.mem_image_of_mem _ occ) (hKX kp)
      · exact Finset.mem_union_right _ c
    · intro hi
      have inBC : i ∈ B ∪ C := by
        rcases Finset.mem_union.mp hi with b | c
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp b).1
        · exact Finset.mem_union_right _ c
      have cov := coverX inBC
      rw [sitesX] at cov
      rcases Finset.mem_union.mp cov with occ | oldSite
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp occ
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk,inBC⟩)
      · exfalso
        rcases Finset.mem_union.mp hi with b | c
        · exact (Finset.mem_sdiff.mp b).2
            (Finset.mem_inter.mpr ⟨oldSite,(Finset.mem_sdiff.mp b).1⟩)
        · exact Finset.disjoint_left.mp coreX c oldSite
  -- the annulus sheet
  have dZ : Disjoint ((sheetOccurrences g MZ).image (siteOf s))
      (LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E))))) :=
    sheet_sites_disjoint g noSeam MZ hMZ oldZ
  have hZY : (sheetOccurrences g MZ).image (siteOf s) ∪
      (LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E))))) ⊆ H.regionSites Dreg hD :=
    sheet_sites_window g noSeam MZ hMZV hD hMZD oldZ
  have hZU : (sheetOccurrences g MZ).image (siteOf s) ∪ LZ ⊆ B ∪ (C ∪ (D ∪ E)) :=
    Finset.union_subset insideZ ((hLZ.trans hL₀).trans
      (Finset.union_subset_union (Finset.Subset.refl B)
        (Finset.subset_union_right.trans Finset.subset_union_right)))
  have hVZ : ∀ j ∈ (sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C),
      siteOf s j ∈ B → j ∈ sheetOccurrences g MZ := by
    intro j hj b
    obtain ⟨occ,-⟩ := Finset.mem_filter.mp hj
    obtain ⟨inM,inW⟩ := Finset.mem_filter.mp occ
    exact Finset.mem_filter.mpr ⟨shared j inM b,inW⟩
  have hKZ : (sheetOld g MX).image (siteOf s) ∩ B ⊆ LZ := by
    intro i hi
    obtain ⟨ix,ib⟩ := Finset.mem_inter.mp hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ix
    obtain ⟨inM,inA⟩ := Finset.mem_filter.mp hk
    have mem : siteOf s k ∈ LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))) := by
      rw [← oldZ]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨shared k inM ib,inA⟩)
    rcases Finset.mem_union.mp mem with z | e
    · exact z
    · exact ((Finset.mem_sdiff.mp e).2 (Finset.mem_union_left _ ib)).elim
  have attachment := glued_visible_eq_attachOn g noSeam hHost hD hCD rfl rfl Z ψ Φ τ formula
  refine ⟨(sheetOld g MX).image (siteOf s) ∩ B,
    (sheetOccurrences g MX).filter (fun k => siteOf s k ∈ B ∪ C),hK,hSL₀.mono_right hKL,
    (Finset.union_subset_union (Finset.Subset.refl _) hKL).trans hbig,hVW,
    sheetLabels H.siteBasis (siteOf s) injV imgV,?_⟩
  have h1 := merges_of_host_readouts H.siteBasis (siteOf s) (W := Bₛ ∪ (Cₛ ∪ D₀)) Z hB hC hDE hUY
    ψ pure hK hKL hSL₀ hbig hSL₁ hbigY
  have h4 := h1 (gluedAttach g noSeam hHost rfl Φ) hVW injV imgV
    (VX := sheetOccurrences g MX) (LX := (sheetOld g MX).image (siteOf s)) hVsub
    (sheetOccurrences_subset g MX) (sheetOccurrences_injOn g MX hMX) hKX oldX dX hXU
    (VZ := sheetOccurrences g MZ) (LZ := LZ)
  have h5 := h4 hVZ (sheetOccurrences_subset g MZ) (sheetOccurrences_injOn g MZ hMZ) hKZ hLZ
    (dZ.mono_right Finset.subset_union_left) hZU dZ hZY
  have h6 := h5
    {(restriction (H := H.siteBasis) (hXU.trans hUY)).mapState
      ((QChannel.traceLeft Z _).mapState ψ)}
    {((restriction (H := H.siteBasis) hZY).ancilla Z).mapState ψ}
    Set.subsingleton_singleton Set.subsingleton_singleton
  refine h6 ?_ (Set.mem_singleton _) ?_ (Set.mem_singleton _)
  · -- the ball readout: trace the spectator
    rw [Set.mem_singleton_iff]
    have window := occReadout_window_eq_host H.siteBasis (siteOf s)
      (Old := H.regionSites Dreg hD) (Window := H.regionSites Dreg hD)
      (L₁ := (A₀).image (siteOf s)) hSL old hwin hbigY (Finset.Subset.refl _)
      (gluedAttach g noSeam hHost rfl Φ) (V := sheetOccurrences g MX)
      (L := (sheetOld g MX).image (siteOf s)) (sheetOccurrences_subset g MX)
      (oldX.trans Finset.subset_union_left) (sheetOccurrences_injOn g MX hMX) rfl dX Z ψ
    rw [restriction_refl_ancilla] at window
    have read := congrArg (fun T : QChannel _ _ => T.mapState τ)
      (occReadout_gluedRegister g noSeam MX hHost rfl hMXV hMX rfl Z)
    have chain := window.trans ((congrArg _ attachment.symm).trans read)
    have traced := congrArg (QChannel.traceLeft Z _).mapState chain
    rw [traceLeft_ancilla_mapState,traceLeft_ancilla_mapState,traceLeft_ancilla_mapState,
      QChannel.mapState_comp,ballSheet] at traced
    have labels : (QChannel.reindex (occLabels H.siteBasis (siteOf s) (siteOf_injOn s hMX)
        sitesX)).mapState ((toSource s hMX hD hMXD).mapState
          ((QChannel.traceLeft Z _).mapState ψ)) =
        (restriction (H := H.siteBasis) (hXU.trans hUY)).mapState
          ((QChannel.traceLeft Z _).mapState ψ) := by
      rw [← QChannel.mapState_comp,labels_toSource s hMX hD hMXD sitesX (hXU.trans hUY)]
    exact traced.trans labels
  · -- the annulus readout: the spectator is kept
    rw [Set.mem_singleton_iff]
    have window := occReadout_window_eq_host H.siteBasis (siteOf s)
      (Old := H.regionSites Dreg hD) (Window := H.regionSites Dreg hD)
      (L₁ := (A₀).image (siteOf s)) hSL old hwin hbigY (Finset.Subset.refl _)
      (gluedAttach g noSeam hHost rfl Φ) (V := sheetOccurrences g MZ)
      (L := LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E))))) (sheetOccurrences_subset g MZ)
      (Finset.union_subset_union hLZ (Finset.Subset.refl _)) (sheetOccurrences_injOn g MZ hMZ)
      rfl dZ Z ψ
    rw [restriction_refl_ancilla] at window
    exact window.trans (annulus_readout_of_glued_attachment g noSeam hHost hD hCD rfl rfl Z ψ Φ τ
      formula hMZV hMZ hMZD oldZ annulusSheet)

/-- **Theorem 9.16 for every purification.** The channel of
`merges_of_attachment_sheets` satisfies
`(id_A ⊗ Tr_C ∘ T)[ψ_{ABE}] = ψ_{AB}` and `T[σ_{BE}] = σ_{BC}` for every
purification `ψ'` of the `BCDE` marginal `σ` of the host state, with any
purifying system `A`. The channel is chosen before the purification. -/
theorem merging_identities_of_attachment_sheets
    (hHost : InjOn s.map CL) {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hCD : s.map '' CL ⊆ Dreg)
    {B C D E : Finset H.Site}
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ H.regionSites Dreg hD)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
    (pure : IsPure ψ)
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (τ : QState (Z × s.RegionBasis V))
    (formula : relabel (g.visibleCoordinatesWith noSeam Z) τ =
      (Φ.ancilla (Z × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z)
        (((toSource s hHost hD hCD).ancilla Z).mapState ψ)))
    {L₀ : Finset H.Site}
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E) (hL₀ : L₀ ⊆ B ∪ E)
    (old : L₀ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))) ⊆ (A₀).image (siteOf s))
    {MX : Set X} (hMXV : MX ⊆ V) (hMX : InjOn s.map MX) (hMXD : s.map '' MX ⊆ Dreg)
    (oldX : (sheetOld g MX).image (siteOf s) ⊆ L₀)
    (insideX : (s.regionSites MX).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (coverX : B ∪ C ⊆ (s.regionSites MX).image (siteOf s))
    (coreX : Disjoint C ((sheetOld g MX).image (siteOf s)))
    (ballSheet : (s.restriction hMXV).mapState ((QChannel.traceLeft Z _).mapState τ) =
      (toSource s hMX hD hMXD).mapState ((QChannel.traceLeft Z _).mapState ψ))
    {MZ : Set X} (hMZV : MZ ⊆ V) (hMZ : InjOn s.map MZ) (hMZD : s.map '' MZ ⊆ Dreg)
    {LZ : Finset H.Site}
    (oldZ : (sheetOld g MZ).image (siteOf s) =
      LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))))
    (hLZ : LZ ⊆ L₀)
    (insideZ : (sheetOccurrences g MZ).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (annulusSheet : ((s.restriction hMZV).ancilla Z).mapState τ =
      ((toSource s hMZ hD hMZD).ancilla Z).mapState ψ)
    (shared : ∀ k ∈ s.regionSites MX, siteOf s k ∈ B → k ∈ s.regionSites MZ) :
    ∃ T : QChannel (Basis H.siteBasis B × Basis H.siteBasis E)
        (Basis H.siteBasis B × Basis H.siteBasis C),
      ∀ (A : Type) [Fintype A] [DecidableEq A]
        (ψ' : QState (A × Basis H.siteBasis B × Basis H.siteBasis C × Basis H.siteBasis D ×
          Basis H.siteBasis E)),
        IsPure ψ' →
        partialTraceLeft ψ'.val = (hostReference H.siteBasis Z hB hC hDE hUY ψ).val →
        ((QChannel.traceRight _ _).ancilla A).mapState
            ((T.ancilla A).mapState ((readBE.ancilla A).mapState ψ')) =
          ((QChannel.traceRight _ _).ancilla A).mapState ((readBC.ancilla A).mapState ψ') ∧
        T.mapState (readBE.mapState (hostReference H.siteBasis Z hB hC hDE hUY ψ)) =
          readBC.mapState (hostReference H.siteBasis Z hB hC hDE hUY ψ) := by
  obtain ⟨Kp,Vs,hK,hSK,hlocal,hV,labels,merges⟩ := merges_of_attachment_sheets g noSeam hHost hD
    hCD hB hC hDE hUY Z ψ pure Φ τ formula seam hL₀ old hMXV hMX hMXD oldX insideX coverX coreX
    ballSheet hMZV hMZ hMZD oldZ hLZ insideZ annulusSheet shared
  exact ⟨_,fun A _ _ ψ' pure' marginal => Merges.on_purification merges ψ' pure' marginal⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.restriction_refl_ancilla,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merges_of_attachment_sheets,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_identities_of_attachment_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merges_of_attachment_sheets
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_identities_of_attachment_sheets
