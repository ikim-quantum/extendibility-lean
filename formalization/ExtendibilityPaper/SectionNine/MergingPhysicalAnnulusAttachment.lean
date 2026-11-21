import ExtendibilityPaper.SectionNine.MergingGluedOccurrenceAnnulus
import ExtendibilityPaper.SectionNine.ReversePhysicalSheetLabels

/-! # The marked annulus readout of the physical merging attachment

The Section 8 gluing formula and agreement of the glued state on the annulus
give the spectator-preserving annulus readout in the physical host register.
The second theorem derives the required agreement from the fixed-boundary
comparison on a marked sheet. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 500000

namespace ExtendibilityPaper.SectionNine.StandardMerging
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy

section Assembly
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
local notation "K" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

/-- The physical attachment to the host reproduces the reference marginal
on the selected annulus occurrences together with the old sites. -/
theorem annulus_readout_of_glued_attachment
    (hHost : InjOn s.map CL) {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hCD : s.map '' CL ⊆ Dreg)
    {L S LZ : Finset H.Site}
    (hS : (Bₛ).image (siteOf s) = S)
    (hL : (A₀).image (siteOf s) = L)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
   
    (Φ : QChannel (Basis K Bₛ) (Basis K Bₛ × Basis K Cₛ × Basis K D₀))
    (τ : QState (Z × s.RegionBasis V))
    (formula : relabel (g.visibleCoordinatesWith noSeam Z) τ =
      (Φ.ancilla (Z × Basis K A₀)).mapState (relabel (g.leftCoordinatesWith Z)
        (((toSource s hHost hD hCD).ancilla Z).mapState ψ)))
    {M : Set X} (hMV : M ⊆ V) (hM : InjOn s.map M) (hMD : s.map '' M ⊆ Dreg)
    (hLZ : (sheetOld g M).image (siteOf s) = LZ)
    (sheet : ((s.restriction hMV).ancilla Z).mapState τ =
      ((toSource s hM hD hMD).ancilla Z).mapState ψ)
    : ((occReadout H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
        (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
        (sheet_sites_disjoint g noSeam M hM hLZ)).ancilla Z).mapState
      (((attachOn H.siteBasis (glued_sites_disjoint g hHost hS hL)
        (glued_sites_window g hD hCD hS hL) (gluedAttach g noSeam hHost hS Φ)).ancilla Z).mapState ψ) =
      ((restriction (H := H.siteBasis) (sheet_sites_window g noSeam M hMV hD hMD hLZ)).ancilla Z).mapState ψ := by
  have attachment := glued_visible_eq_attachOn g noSeam hHost hD hCD hS hL Z ψ Φ τ formula
  have annulus := glued_sheet_readout g noSeam M hHost hL hMV hM hD hMD hLZ Z ψ τ sheet
  exact (congrArg
    (((occReadout H.siteBasis (siteOf s) (sheetOccurrences_subset g M)
      (sheetOld_sites_subset g M hL hLZ) (sheetOccurrences_injOn g M hM) rfl
      (sheet_sites_disjoint g noSeam M hM hLZ)).ancilla Z).mapState)
    attachment.symm).trans annulus

end Assembly

/-! ### The annulus sheet from the fixed-boundary comparison -/

section Marked
open Metric
open scoped Manifold ContDiff
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical
universe u
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (ref : Reference b Q fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] (t : Source H T)
set_option quotPrecheck false
local notation "a" => (8*r)
local notation "haR" => MainScales.constants_working_width_lt hr hs
local notation "s" => workingSource H ref.base a (by positivity) haR
local notation "W" => selectedWitnessRegion b a fixed (2*r)
local notation "V" => visibleRegion b a
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)
local notation "J₀" => (Region.collar ref (Region.basePoint ref)).region
local notation "cV" => original_image_subset_visible a J₀
variable {L B : Type*} [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  {sL : Source H L} {sB : Source H B} {VL WL : Set L} {VB WB : Set B} {X Y : Set T}
  (g : Placement sL sB t VL WL VB WB X Y r)
local notation "CL" => (g.eL.map '' VL)

/-- The restriction of the glued state to the visible annulus sheet is the
pullback of the physical purification. This is the fixed-boundary annulus
comparison applied to the glued state: the fixed collar of the reference
annulus lies in the left core, where the glued state is protected. -/
theorem glued_annulus_sheet_of_marked
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X)
    (hcap : range ((j.restrict vW).restrict cV).lift⊆CL)
    {c : Ambient d} {len : ℝ} {hQ : 0<Q} {hlen : 4*Q≤len}
    (path : RoundTerminalPath ref c len hQ hlen)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D⊆U) (hWD : (s).map '' W⊆D)
    (hHost : InjOn t.map CL) (hCD : t.map '' CL⊆D)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
    (γ : QState (P × t.RegionBasis X))
    (hγ : γ ∈ (constraints t (BallDataOn.ofFiniteState hU σ) Y r
      (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla
        P (t.regionSites_mono g.visible_subset_witness))
    (hprotect : ((t.restriction g.leftCore_subset).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource t hHost hD hCD).ancilla P).mapState ψ) :
    ((t.restriction hx).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource t ((j.restrict vW).injOn_image (hj.mono vW)) hD
        ((j.restrict vW).image_eq.symm.subset.trans ((image_mono vW).trans hWD))).ancilla
          P).mapState ψ :=
  host_marginal_on_marked ref hr hs t g.visible_subset_witness g.leftCore_subset j hj hy hx hcap
    path hU σ hmicro hsmall hguard hσ hD hDU hWD hHost hCD P ψ hm γ hγ hprotect

end Marked

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.annulus_readout_of_glued_attachment,
      ``ExtendibilityPaper.SectionNine.StandardMerging.glued_annulus_sheet_of_marked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
