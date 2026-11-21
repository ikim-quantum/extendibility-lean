import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorSheetReadout

/-! The exterior readout of the standard merging configuration, with the
reference annulus, its terminal path and the sheet lift assembled.

For every physical sphere with `640a ≤ s`, every centre `c` and every
sufficiently large radius `L`, the configuration lies in `closedBall c L`
and there is a guard radius such that the following holds for every glued
bridge `Q` with a continuous section `f` of its physical map over
`Yh \ thickening (a/2) Γ`, `closedBall c L ⊆ Yh`. Let `γ` be a state with
spectator `P` on a region `X` of the bridge that is admissible on `Y ⊇ X`,
and `ψ` a state on `P × D`, `closedBall c L ⊆ D ⊆ U`, whose marginal on
`D` is the restriction of an extendible `σ` on `U`. If `γ` agrees with
`ψ` on the selected occurrences of the outer shell of width `Qr` of the
ball, then `γ` agrees with `ψ` on the selected occurrences of `B` and of
the part of the ball outside `BCDE`. The state `ψ` is not assumed to
extend beyond `D`, and no collar outside the sphere of radius `L` is
used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace TameRelative MicroRecipe WorkingCollar SmoothHoledBall
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical
universe u v
variable {d : ℕ} [NeZero d]

/-- **The exterior readout of the standard merging configuration on the
selected sheet.** -/
theorem exterior_readout_on_sheet (F : SmoothDiskEmbedding d) (i : Fin d)
    {s a w₀ b Qr r : ℝ} (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Qr) (hQb : Qr ≤ b/512)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (hs : r ≤ (MainScales.constants d).macroscopic*Qr)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (configuration F i a).support ⊆ closedBall c L ∧
      ∃ guard : ℝ, ∀ {T S K Wn D₀ : Set (Ambient d)} {r₀ : ℝ} (Q : Overlap T S K Wn D₀ r₀)
        (H : AmbientSpinSystem.{0,u} (Ambient d)) {Yh : Set (Ambient d)}
        (_ : closedBall c L ⊆ Yh)
        (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),Q.Bridge))
        (right : ∀ x,Q.phys (f x)=x.val) {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
        (σ : H.RegionState U hU) {micro : ℝ} (_ : 0 < micro)
        (_ : micro ≤ (MainScales.constants d).microscopic*r) (_ : closedBall 0 guard ⊆ U)
        (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
        {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D ⊆ U)
        (hLD : closedBall c L ⊆ D) {X Y : Set Q.Bridge} (hXY : X ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L) ⊆ Y)
        (_ : selectedOccurrences Q f (closedBall c L \
          {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4}) ⊆ X)
        (hCX : selectedOccurrences Q f (outerShell c L Qr) ⊆ X)
        (P : Type v) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
        (_ : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
        (γ : QState (P × (physicalSource Q H).RegionBasis X))
        (_ : γ∈(constraints (physicalSource Q H) (BallDataOn.ofFiniteState hU σ) Y r
          (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
            ((physicalSource Q H).regionSites_mono hXY))
        (_ : (((physicalSource Q H).restriction hCX).ancilla P).mapState γ=
          ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right _) hD
            ((phys_selectedOccurrences_subset Q H f right _).trans
              ((outerShell_subset c L Qr).trans hLD))).ancilla P).mapState ψ)
        {J : Set (Ambient d)}
        (hJ : J ⊆ (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B),
        ∃ (hJX : selectedOccurrences Q f J ⊆ X) (hJD : J ⊆ D),
          (((physicalSource Q H).restriction hJX).ancilla P).mapState γ=
            ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right J) hD
              ((phys_selectedOccurrences_subset Q H f right J).trans hJD)).ancilla P).mapState
                ψ := by
  obtain ⟨-,reach,L₀,hL₀,hall⟩ := ReadoutSeed.exterior_annulus_readout F i Pc wide hw₀ hw₀a hb
    hbw hQ hQb hr.le margin c
  obtain ⟨L₁,hL₁⟩ := exists_support_subset_closedBall F i Pc.ha c
  refine ⟨max L₀ L₁,lt_max_of_lt_left hL₀,fun L hLL => ?_⟩
  have hsup := hL₁ L ((le_max_right _ _).trans hLL)
  obtain ⟨hL,hscale,hhole,rest⟩ := hall L ((le_max_left _ _).trans hLL)
  let hreg := fun z : {z : Ambient d |
      patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z=2*b/4} =>
    QuarterNeighborhood.boundary_regular (ReadoutSeed.isCompact_exteriorCore F i a a w₀) (w₀/2)
      reach (by positivity : 0 < 2*b) (by linarith) ⟨z.val,z.property⟩
  let := sourceChartedSpace (QuarterNeighborhood.contDiff_definingFunction
    (ReadoutSeed.exteriorCore F i a a w₀) (2*b) (by positivity)) hL hhole hreg
  let := boundaryChartedSpace (QuarterNeighborhood.contDiff_definingFunction
    (ReadoutSeed.exteriorCore F i a a w₀) (2*b) (by positivity)) hL hhole hreg
  let := source_isManifold (QuarterNeighborhood.contDiff_definingFunction
    (ReadoutSeed.exteriorCore F i a a w₀) (2*b) (by positivity)) hL hhole hreg
  let := boundary_isManifold (QuarterNeighborhood.contDiff_definingFunction
    (ReadoutSeed.exteriorCore F i a a w₀) (2*b) (by positivity)) hL hhole hreg
  obtain ⟨ref,hbase,hcollar,⟨path⟩⟩ := rest
  refine ⟨hsup,path.guard.radius,?_⟩
  intro T S K Wn D₀ r₀ Q H Yh hYh f right U hU σ micro hmicro hsmall hguard hσ D hD hDU hLD X Y
    hXY hfY hfX hCX P _ _ ψ hm γ hγ hprotect J hJ
  have cover := hJ.trans (exterior_cover F i Pc wide hw₀ hw₀a hb hbw hsup)
  obtain ⟨hJX,eq⟩ := exterior_sheet_marginal.{u,v} Q H F i Pc wide hw₀ hw₀a hb hbw hr hrb margin
    reach hL hhole hYh f right ref hbase hcollar hr hs path hU σ hmicro hsmall hguard hσ hD hDU
    hLD hXY hfY hfX hCX P ψ hm γ hγ hprotect cover
  exact ⟨hJX,(cover.trans sdiff_subset).trans hLD,eq⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_readout_on_sheet] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
