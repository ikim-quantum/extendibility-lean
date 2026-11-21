import ExtendibilityPaper.SectionNine.MergingSmallRatioAttachment

/-! # The common occurrences in the two merging readouts

The ball is restricted to the physical sites of B and C. The annulus is
restricted to B and the sites of the purification ball outside BCDE.
When both are taken in one embedded sheet, every occurrence over B is
the same on the two readouts. The old and bridge registers are derived
from their locations in the attachment.
-/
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


/-- Restricting a geometric section to a physical readout selects exactly
the sites in that readout, including any sites on its boundary. -/
theorem physical_sites_on_sheet (K : Set X) (J : Set E) (hJ : Bornology.IsBounded J)
    (covered : J ⊆ s.map '' K) :
    (s.regionSites (K ∩ s.map ⁻¹' J)).image (siteOf s) = H.regionSites J hJ := by
  ext i
  constructor
  · intro hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact (H.mem_regionSites ..).mpr (k.property ▸ ((s.mem_regionSites _ _).mp hk).2)
  · intro hi
    have hx := (H.mem_regionSites ..).mp hi
    obtain ⟨x,hK,hxpos⟩ := covered hx
    let k : s.Occurrence := ⟨(i,x),hxpos⟩
    exact Finset.mem_image.mpr ⟨k,(s.mem_regionSites _ _).mpr ⟨hK,show s.map x ∈ J from hxpos.symm ▸ hx⟩,rfl⟩

/-- The ball and exterior annulus on one sheet cover the two physical
readout registers of the manuscript exactly. -/
theorem physical_readout_registers (q : Geometry.MicroRecipe.Configuration E)
    (K : Set X) {Y : Set E} (hY : Bornology.IsBounded Y) (qY : q.support ⊆ Y)
    (coverBall : q.B ∪ q.C ⊆ s.map '' K)
    (coverAnn : q.B ∪ (Y \ q.support) ⊆ s.map '' K) :
    let q₀ := q.ambientConfiguration H (hY.subset qY)
    (s.regionSites (K ∩ s.map ⁻¹' (q.B ∪ q.C))).image (siteOf s) = q₀.B ∪ q₀.C ∧
    (s.regionSites (K ∩ s.map ⁻¹' (q.B ∪ (Y \ q.support)))).image (siteOf s) =
      q₀.B ∪ (H.regionSites Y hY \ (q₀.B ∪ (q₀.C ∪ (q₀.D ∪ q₀.E)))) := by
  dsimp only
  have hb := q.B_subset_support.trans qY
  have hbc := hY.subset (union_subset hb (q.C_subset_support.trans qY))
  have hExt := hY.subset (union_subset hb (sdiff_subset : Y \ q.support ⊆ Y))
  rw [physical_sites_on_sheet K _ hbc coverBall,physical_sites_on_sheet K _ hExt coverAnn]
  constructor <;> ext i <;>
    simp [Geometry.MicroRecipe.Configuration.support, or_assoc]

include noSeam in
/-- Occurrence-level inputs of the merging channel for two restrictions of
a common sheet. The old exterior includes every host site outside the
configuration. Only old sites in B need to be retained inside it. -/
theorem common_sheet_registers {MX MZ K : Set X} (hK : InjOn s.map K)
    (hXK : MX ⊆ K) (hZK : MZ ⊆ K) (hZV : MZ ⊆ V)
    {B C D E Y : Finset H.Site}
    (ball : (s.regionSites MX).image (siteOf s) = B ∪ C)
    (annulus : (s.regionSites MZ).image (siteOf s) = B ∪ (Y \ (B ∪ (C ∪ (D ∪ E)))))
    (core : ∀ k ∈ s.regionSites MX, siteOf s k ∈ C → k ∈ s.regionSites CR)
    (bridge : (s.regionSites CR).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E) :
    ∃ L₀ : Finset H.Site, L₀ ⊆ B ∧
      L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E)))) ⊆ (A₀).image (siteOf s) ∧
      (sheetOld g MX).image (siteOf s) ⊆ L₀ ∧
      Disjoint C ((sheetOld g MX).image (siteOf s)) ∧
      (sheetOld g MZ).image (siteOf s) = L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E)))) ∧
      (sheetOccurrences g MZ).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)) ∧
      ∀ k ∈ s.regionSites MX, siteOf s k ∈ B → k ∈ s.regionSites MZ := by
  classical
  let old := (sheetOld g MZ).image (siteOf s)
  let outside := Y \ (B ∪ (C ∪ (D ∪ E)))
  have share (k) (hk : k ∈ s.regionSites MX) (b : siteOf s k ∈ B) : k ∈ s.regionSites MZ := by
    have hz : siteOf s k ∈ (s.regionSites MZ).image (siteOf s) :=
      annulus ▸ Finset.mem_union_left _ b
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hz
    have jeq : j=k := siteOf_injOn s hK (s.regionSites_mono hZK hj) (s.regionSites_mono hXK hk) eq
    exact jeq ▸ hj
  have noOld : Disjoint C ((sheetOld g MX).image (siteOf s)) := by
    apply Finset.disjoint_left.mpr
    rintro i ci hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨inX,inOld⟩ := Finset.mem_filter.mp hk
    exact Finset.disjoint_left.mp noSeam (s.regionSites_mono sdiff_subset inOld) (core k inX ci)
  have inside : (sheetOccurrences g MZ).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp ((Finset.mem_filter.mp hk).2) with atB | atRest
    · rcases Finset.mem_union.mp (seam (Finset.mem_image_of_mem _ atB)) with b | e
      · exact Finset.mem_union_left _ b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ e))
    · apply bridge
      apply Finset.mem_image_of_mem
      rcases Finset.mem_union.mp atRest with c | other
      · exact s.regionSites_mono g.C_visible c
      · exact s.regionSites_mono sdiff_subset other
  have outsideOld : outside ⊆ old := by
    intro i hi
    have member : i ∈ (s.regionSites MZ).image (siteOf s) := annulus ▸ Finset.mem_union_right _ hi
    rw [sheet_sites_eq g noSeam MZ hZV rfl] at member
    exact (Finset.mem_union.mp member).resolve_left (fun h => (Finset.mem_sdiff.mp hi).2 (inside h))
  have oldLocations : old ⊆ B ∪ outside := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact annulus ▸ Finset.mem_image_of_mem (siteOf s) (Finset.mem_filter.mp hk).1
  have oldEq : old = (old ∩ B) ∪ outside := by
    ext i
    constructor
    · intro hi
      exact (Finset.mem_union.mp (oldLocations hi)).elim
        (fun b => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,b⟩)) (Finset.mem_union_right _)
    · intro hi
      exact (Finset.mem_union.mp hi).elim (fun h => (Finset.mem_inter.mp h).1) (fun h => outsideOld h)
  refine ⟨old ∩ B, Finset.inter_subset_right, ?_, ?_, noOld, oldEq, inside, share⟩
  · rw [← oldEq]
    exact sheetOld_sites_subset g MZ rfl rfl
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨inX,inOld⟩ := Finset.mem_filter.mp hk
    have bc : siteOf s k ∈ B ∪ C := ball ▸ Finset.mem_image_of_mem (siteOf s) inX
    have b := (Finset.mem_union.mp bc).resolve_right (fun c => Finset.disjoint_left.mp noOld c
      (Finset.mem_image_of_mem _ hk))
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨share k inX b,inOld⟩),b⟩

/-- A single local channel on the shared sheet satisfies the merging predicate. -/
theorem merging_channel_on_common_sheet
    {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL ⊆ Dreg)
    {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hrR : r ≤ R)
    {B C D E : Finset H.Site}
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ H.regionSites Dreg hD)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
    (pure : IsPure ψ)
    -- the output of the attachment for the pullback of `ψ` to the host
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (output : ∃ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ) ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        (Φ.ancilla (Z × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z)
          (g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ))))
    {K MX MZ : Set X} (hKV : K ⊆ V) (hKD : s.map '' K ⊆ Dreg) (hK : InjOn s.map K)
    (hX : MX ⊆ K) (hZ : MZ ⊆ K)
    (ball : (s.regionSites MX).image (siteOf s) = B ∪ C)
    (annulus : (s.regionSites MZ).image (siteOf s) = B ∪
      (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))))
    (core : ∀ k ∈ s.regionSites MX, siteOf s k ∈ C → k ∈ s.regionSites CR)
    (bridge : (s.regionSites CR).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E)
    (ballSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      (s.restriction (hX.trans hKV)).mapState ((QChannel.traceLeft Z _).mapState τ) =
        (toSource s (hK.mono hX) hD ((image_mono hX).trans hKD)).mapState ((QChannel.traceLeft Z _).mapState ψ))
    (annulusSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        ((toSource s (host_core_injOn g hW) hD (host_core_subset g hWD)).ancilla Z).mapState ψ →
      ((s.restriction (hZ.trans hKV)).ancilla Z).mapState τ =
        ((toSource s (hK.mono hZ) hD ((image_mono hZ).trans hKD)).ancilla Z).mapState ψ)
    :
    ∃ T : QChannel (Basis H.siteBasis B × Basis H.siteBasis E) (Basis H.siteBasis B × Basis H.siteBasis C),
      Merges (hostReference H.siteBasis Z hB hC hDE hUY ψ) T := by
  obtain ⟨L,kept,host,oldX,noOld,oldZ,insideZ,shared⟩ := common_sheet_registers g noSeam hK hX hZ
    (hZ.trans hKV) ball annulus core bridge seam
  have inside : B ∪ C ⊆ B ∪ (C ∪ (D ∪ E)) :=
    Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  obtain ⟨τ,member,protect,formula⟩ := output
  obtain ⟨_,_,visible⟩ := ReversePhysical.cap_visible_with_reference g hD hW hWD Z ψ
  rw [visible] at protect formula
  obtain ⟨_,_,_,_,_,_,_,merge⟩ := merges_of_attachment_sheets g noSeam (host_core_injOn g hW) hD
    (host_core_subset g hWD) hB hC hDE hUY Z ψ pure Φ τ formula
    seam (kept.trans Finset.subset_union_left) host (hX.trans hKV) (hK.mono hX)
    ((image_mono hX).trans hKD) oldX (ball ▸ inside) ball.symm.subset noOld (ballSheet τ member)
    (hZ.trans hKV) (hK.mono hZ) ((image_mono hZ).trans hKD) oldZ (Finset.Subset.refl L)
    insideZ (annulusSheet τ member protect) shared
  exact ⟨_,merge⟩

/-- The same channel realizes both manuscript identities for every purification.
Both restricted readouts are taken in one embedded section of the glued host. -/
theorem merging_identities_on_common_sheet
    {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL ⊆ Dreg)
    {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hrR : r ≤ R)
    {B C D E : Finset H.Site}
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ H.regionSites Dreg hD)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
    (pure : IsPure ψ)
    -- the output of the attachment for the pullback of `ψ` to the host
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (output : ∃ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ) ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        (Φ.ancilla (Z × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z)
          (g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ))))
    {K MX MZ : Set X} (hKV : K ⊆ V) (hKD : s.map '' K ⊆ Dreg) (hK : InjOn s.map K)
    (hX : MX ⊆ K) (hZ : MZ ⊆ K)
    (ball : (s.regionSites MX).image (siteOf s) = B ∪ C)
    (annulus : (s.regionSites MZ).image (siteOf s) = B ∪
      (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))))
    (core : ∀ k ∈ s.regionSites MX, siteOf s k ∈ C → k ∈ s.regionSites CR)
    (bridge : (s.regionSites CR).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E)
    (ballSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      (s.restriction (hX.trans hKV)).mapState ((QChannel.traceLeft Z _).mapState τ) =
        (toSource s (hK.mono hX) hD ((image_mono hX).trans hKD)).mapState ((QChannel.traceLeft Z _).mapState ψ))
    (annulusSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        ((toSource s (host_core_injOn g hW) hD (host_core_subset g hWD)).ancilla Z).mapState ψ →
      ((s.restriction (hZ.trans hKV)).ancilla Z).mapState τ =
        ((toSource s (hK.mono hZ) hD ((image_mono hZ).trans hKD)).ancilla Z).mapState ψ)
    :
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
  obtain ⟨T,merge⟩ := merging_channel_on_common_sheet g noSeam hD hW hWD data hrR hB hC hDE hUY
    Z ψ pure Φ output hKV hKD hK hX hZ ball annulus core bridge seam ballSheet annulusSheet
  exact ⟨T,fun A _ _ ψ' pure' marg => Merges.on_purification merge ψ' pure' marg⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.common_sheet_registers

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.physical_readout_registers,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_identities_on_common_sheet] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
