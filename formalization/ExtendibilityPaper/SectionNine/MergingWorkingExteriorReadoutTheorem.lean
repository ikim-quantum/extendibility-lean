import ExtendibilityPaper.SectionNine.MergingWorkingExteriorReadout

/-! The exterior readout of the standard merging configuration on an
arbitrary compact source, in the form of the annulus comparison of
`SmallRatio.physical_merging_on_common_sheet`.

For every physical sphere with `640a ≤ s`, every centre `c` and every
sufficiently large `L`, there is a guard radius such that the following
holds for every source `t` over a compact space and every continuous
section `f` of its physical map over `Yh \ thickening (a/2) Γ`,
`closedBall c L ⊆ Yh`. Let `Xv ⊆ Xw` be regions of `t` and `C ⊆ Xv` a
region on which `t.map` is injective. Suppose the occurrences selected by
`f` over the closed ball lie in `Xw`, those over the ball outside the open
complementary disk lie in `Xv`, and those over the outer shell of width
`Qr` lie in `C`. Then a state `τ` with spectator `P` on `Xv` that is
admissible on `Xw` and has the marginal of `ψ` on `C` has the marginal of
`ψ` on every `M ⊆ range f` lying over `B` and the part of the ball outside
`BCDE`.

The section is used over the closed ball only: the selected witness of the
reference annulus has no collar over the fixed outer sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace TameRelative MicroRecipe WorkingCollar SmoothHoledBall
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical MaterialCollar
universe u v w
variable {d : ℕ} [NeZero d]

/-- **The exterior readout on any source, for a given reference.** -/
theorem working_exterior_sheet_marginal {H : AmbientSpinSystem.{0,u} (Ambient d)} {X : Type w}
    [TopologicalSpace X] [CompactSpace X] (t : Source H X) (F : SmoothDiskEmbedding d)
    (i : Fin d) {s a w₀ b Qr r L : ℝ} {c : Ambient d} (Pc : ReachIsotopy.Physical F i s a)
    (wide : 640*a ≤ s) (hw₀ : 0 < w₀) (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (margin : 2*r+w₀ ≤ a/4)
    (reach : HasReach (ReadoutSeed.exteriorCore F i a a w₀) (w₀/2)) (hL : 0 < L)
    (hhole : {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z ≤ 2*b/4} ⊆
      ball c L)
    {Yh : Set (Ambient d)} (hYh : closedBall c L ⊆ Yh)
    (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),X))
    (right : ∀ x,t.map (f x)=x.val) :
    HoledBallSourceReadout.{u,v} t f
      (QuarterNeighborhood.contDiff_definingFunction (ReadoutSeed.exteriorCore F i a a w₀) (2*b)
        (by positivity)) hL hhole
      (fun z hz => QuarterNeighborhood.boundary_regular
        (ReadoutSeed.isCompact_exteriorCore F i a a w₀) (w₀/2) reach (by positivity : 0 < 2*b)
        (by linarith) ⟨z,hz⟩) Qr r := by
  apply holedBall_marginal_of_source_section t f right
  · apply (patchReadout_normalTube_injOn (ReadoutSeed.isCompact_exteriorCore F i a a w₀) reach hb
      (by linarith)).mono
    rintro ⟨z,q⟩ ⟨hz,hq⟩
    exact ⟨hz,by linarith [hq.1],by linarith [hq.2]⟩
  · intro p hp near
    exact ⟨hYh hp,ReadoutSeed.exterior_witness_avoids_band F i Pc wide hw₀ hw₀a hb hbw hr.le
      margin near⟩

/-- **The exterior readout of the standard merging configuration on any
compact source.** -/
theorem working_exterior_readout (F : SmoothDiskEmbedding d) (i : Fin d) {s a w₀ b Qr r : ℝ}
    (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Qr) (hQb : Qr ≤ b/512)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (hs : r ≤ (MainScales.constants d).macroscopic*Qr)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (configuration F i a).support ⊆ closedBall c L ∧
      ∃ guard : ℝ, ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) {X : Type w}
        [TopologicalSpace X] [CompactSpace X] (t : Source H X) {Yh : Set (Ambient d)}
        (_ : closedBall c L ⊆ Yh)
        (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),X))
        (_ : ∀ x,t.map (f x)=x.val) {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
        (σ : H.RegionState U hU) {micro : ℝ} (_ : 0 < micro)
        (_ : micro ≤ (MainScales.constants d).microscopic*r) (_ : closedBall 0 guard ⊆ U)
        (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
        {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D ⊆ U)
        (_ : closedBall c L ⊆ D) {Xv Xw C : Set X} (hXY : Xv ⊆ Xw)
        (_ : sectionOccurrences f (closedBall c L) ⊆ Xw)
        (_ : sectionOccurrences f (closedBall c L \
          {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4}) ⊆ Xv)
        (hCX : C ⊆ Xv) (hCi : InjOn t.map C) (hCD : t.map '' C ⊆ D)
        (_ : sectionOccurrences f (outerShell c L Qr) ⊆ C)
        (P : Type v) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
        (_ : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
        (τ : QState (P × t.RegionBasis Xv))
        (_ : τ∈(constraints t (BallDataOn.ofFiniteState hU σ) Xw r
          (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
            (t.regionSites_mono hXY))
        (_ : ((t.restriction hCX).ancilla P).mapState τ=
          ((toSource t hCi hD hCD).ancilla P).mapState ψ)
        {M : Set X} (_ : M ⊆ range f)
        (_ : t.map '' M ⊆
          (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B)
        (hMX : M ⊆ Xv) (hM : InjOn t.map M) (hMD : t.map '' M ⊆ D),
        ((t.restriction hMX).ancilla P).mapState τ=
          ((toSource t hM hD hMD).ancilla P).mapState ψ := by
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
  intro H X _ _ t Yh hYh f right U hU σ micro hmicro hsmall hguard hσ D hD hDU hLD Xv Xw C hXY hfY
    hfX hCX hCi hCD hfC P _ _ ψ hm τ hτ hprotect M hMf hMJ hMX hM hMD
  exact working_exterior_sheet_marginal.{u,v,w} t F i Pc wide hw₀ hw₀a hb hbw hr hrb margin reach
    hL hhole hYh f right ref hbase hcollar hr hs path hU σ hmicro hsmall hguard hσ hD hDU hLD hXY
    hfY hfX hCX hCi hCD hfC P ψ hm τ hτ hprotect hMf
    (hMJ.trans (exterior_cover F i Pc wide hw₀ hw₀a hb hbw hsup)) hMX hM hMD

end ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.working_exterior_sheet_marginal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.working_exterior_readout]
      do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
