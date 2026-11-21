import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorSheet

/-! The exterior readout of the standard merging configuration on the
selected sheet.

`holedBall_annulus_marginal` derives the sheet lift for a reference on a
holed ball based at the inclusion. The selected witness is embedded by the
normal strip of the hole and lies in the closed ball; a point of it is
outside the open hole or within `2r` of its boundary, so `room` places it
in the domain of the section. The fixed collar is the outer shell.

`exterior_sheet_marginal` discharges the strip and the placement for the
complementary disk of `exterior_annulus_readout`, with the section over
`Yh \ thickening (a/2) Γ` for any host `Yh` containing the closed ball.
`exterior_cover` shows that the annulus contains `B` and the part of the
ball outside `BCDE`. -/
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
variable {d : ℕ} [NeZero d] {T S K Wn D₀ : Set (Ambient d)} {r₀ : ℝ}
    (Q : Overlap T S K Wn D₀ r₀) (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The outer shell of width `Qr` of a closed ball. -/
def outerShell (c : Ambient d) (L Qr : ℝ) : Set (Ambient d) :=
  {x | L-Qr ≤ dist x c ∧ dist x c ≤ L}

theorem outerShell_subset (c : Ambient d) (L Qr : ℝ) : outerShell c L Qr ⊆ closedBall c L :=
  fun _ hx => mem_closedBall.mpr hx.2

/-- **The spectator-preserving readout on a holed ball through a
section.** For every reference on the holed ball based at the inclusion
with fixed collar the outer shell and with a round terminal path: a state
of the bridge with spectator `P` on `X` that is admissible on `Y` and
agrees with the purification `ψ` of the host on the selected occurrences
of the outer shell agrees with `ψ` on the selected occurrences of every
subset `J` of the closed ball outside the open hole. -/
def HoledBallSheetReadout {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) {g : Ambient d → ℝ} {wv L : ℝ} {c : Ambient d}
    (hg : ContDiff ℝ ∞ g) (hL : 0 < L) (hhole : {z | g z ≤ wv} ⊆ ball c L)
    (reg : ∀ z, g z=wv → 0 < ‖fderiv ℝ g z‖) (Qr r : ℝ) : Prop :=
    let hreg := fun z : {z : Ambient d | g z=wv} => reg _ z.property
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    letI := source_isManifold hg hL hhole hreg
    letI := boundary_isManifold hg hL hhole hreg
    ∀ (ref : Reference (immersedRegion hg hL hhole hreg).boundary Qr (outerBoundary g wv c L))
      (_ : ∀ x, ref.base.f.map x=x.val)
      (_ : ref.base.f.map '' ref.collar.region=outerShell c L Qr)
      (hr : 0 < r) (hs : r ≤ (MainScales.constants d).macroscopic*Qr) {hQ : 0 < Qr}
      {hscale : 4*Qr ≤ L} (path : RoundTerminalPath ref c L hQ hscale) {U : Set (Ambient d)}
      (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (_ : 0 < micro)
      (_ : micro ≤ (MainScales.constants d).microscopic*r)
      (_ : closedBall 0 path.guard.radius ⊆ U)
      (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
      {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D ⊆ U)
      (hLD : closedBall c L ⊆ D) {X Y : Set Q.Bridge} (hXY : X ⊆ Y)
      (_ : selectedOccurrences Q f (closedBall c L) ⊆ Y)
      (_ : selectedOccurrences Q f (closedBall c L \ {z | g z < wv}) ⊆ X)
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
      {J : Set (Ambient d)} (hJ : J ⊆ closedBall c L \ {z | g z < wv}),
      ∃ hJX : selectedOccurrences Q f J ⊆ X,
        (((physicalSource Q H).restriction hJX).ancilla P).mapState γ=
          ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right J) hD
            ((phys_selectedOccurrences_subset Q H f right J).trans
              ((hJ.trans sdiff_subset).trans hLD))).ancilla P).mapState ψ

/-- **The readout on a holed ball from the normal strip and the placement
of the witness in the domain of the section.** -/
theorem holedBall_annulus_marginal {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) {g : Ambient d → ℝ} {wv L Qr r : ℝ} {c : Ambient d}
    (hg : ContDiff ℝ ∞ g) (hL : 0 < L) (hhole : {z | g z ≤ wv} ⊆ ball c L)
    (reg : ∀ z, g z=wv → 0 < ‖fderiv ℝ g z‖)
    (hstrip : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=wv} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioc (-(2*r)) 0))
    (room : ∀ p∈closedBall c L, (wv ≤ g p ∨ ∃ q, g q=wv ∧ dist p q < 2*r) → p∈V) :
    HoledBallSheetReadout.{u,v} Q H f right hg hL hhole reg Qr r := by
  let hreg := fun z : {z : Ambient d | g z=wv} => reg _ z.property
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let := source_isManifold hg hL hhole hreg
  let := boundary_isManifold hg hL hhole hreg
  let : CompactSpace (Source g wv c L) := isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
  intro ref hbase hcollar hr hs hQ hscale path U hU σ micro hmicro hsmall hguard hσ D hD hDU hLD
    X Y hXY hfY hfX hCX P _ _ ψ hm γ hγ hprotect J hJ
  obtain ⟨hj,himg⟩ := selected_completion_of_missing_strip hg hL hhole reg hstrip (8*r) ref.base
    hbase
  have inV : ref.base.completedMap (8*r) ''
      selectedWitnessRegion (immersedRegion hg hL hhole hreg).boundary (8*r)
        (outerBoundary g wv c L) (2*r) ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    apply room _ (himg ⟨z,hz,rfl⟩)
    rcases ReadoutSeed.holedBall_witness_image hg hL hhole hreg ref hbase (8*r) (2*r) z hz with
      h|h
    · exact Or.inl h.2
    · exact Or.inr h
  have hA : range ref.base.f.map=closedBall c L \ {z | g z < wv} := by
    rw [←sublevel_eq hL hhole]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [hbase]
      exact x.property
    · intro hy
      exact ⟨⟨y,hy⟩,hbase _⟩
  have hC : ref.base.f.map '' (Region.collar ref (Region.basePoint ref)).region ⊆
      outerShell c L Qr := by
    rw [←hcollar]
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨_,⟨z,rfl⟩,(ref.collar.normal_formula z).trans
      ((Region.collar ref (Region.basePoint ref)).normal_formula z).symm⟩
  exact annulus_marginal_of_section Q H ref hr hs f right hj inV himg hA hC path hU σ hmicro
    hsmall hguard hσ hD hDU (himg.trans hLD) ((outerShell_subset c L Qr).trans hLD) hXY hfY hfX
    hCX P ψ hm γ hγ hprotect hJ ((hJ.trans sdiff_subset).trans hLD)

/-- **The exterior readout of the standard merging configuration on the
selected sheet.** The section is over the host outside the open
`a/2`-neighbourhood of the middle band, for any host containing the closed
ball. -/
theorem exterior_sheet_marginal (F : SmoothDiskEmbedding d) (i : Fin d) {s a w₀ b Qr r L : ℝ}
    {c : Ambient d} (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hr : 0 < r) (hrb : 2*r ≤ b/512)
    (margin : 2*r+w₀ ≤ a/4) (reach : HasReach (ReadoutSeed.exteriorCore F i a a w₀) (w₀/2))
    (hL : 0 < L)
    (hhole : {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z ≤ 2*b/4} ⊆
      ball c L)
    {Yh : Set (Ambient d)} (hYh : closedBall c L ⊆ Yh)
    (f : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) :
    HoledBallSheetReadout.{u,v} Q H f right
      (QuarterNeighborhood.contDiff_definingFunction (ReadoutSeed.exteriorCore F i a a w₀) (2*b)
        (by positivity)) hL hhole
      (fun z hz => QuarterNeighborhood.boundary_regular
        (ReadoutSeed.isCompact_exteriorCore F i a a w₀) (w₀/2) reach (by positivity : 0 < 2*b)
        (by linarith) ⟨z,hz⟩) Qr r := by
  apply holedBall_annulus_marginal
  · apply (patchReadout_normalTube_injOn (ReadoutSeed.isCompact_exteriorCore F i a a w₀) reach hb
      (by linarith)).mono
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,by linarith [ht.1],by linarith [ht.2]⟩
  · intro p hp near
    exact ⟨hYh hp,ReadoutSeed.exterior_witness_avoids_band F i Pc wide hw₀ hw₀a hb hbw hr.le
      margin near⟩

/-- **The exterior annulus contains `B` and the part of the ball outside
`BCDE`.** -/
theorem exterior_cover (F : SmoothDiskEmbedding d) (i : Fin d) {s a w₀ b L : ℝ} {c : Ambient d}
    (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀) (hw₀a : w₀ ≤ a/1024)
    (hb : 0 < b) (hbw : b ≤ w₀/8) (hsup : (configuration F i a).support ⊆ closedBall c L) :
    (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B ⊆
      closedBall c L \
        {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4} := by
  obtain ⟨⟨D,image,-,sub,disj,-⟩,-⟩ := ReadoutSeed.exterior_annulus_readout F i Pc wide hw₀ hw₀a
    hb hbw (Q:=b/512) (r:=0) (by positivity) le_rfl le_rfl (by linarith) c
  have inD : {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4} ⊆
      D.image := by
    rw [image]
    intro z hz
    show patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z ≤ 2*b/4
    exact le_of_lt hz
  rintro z (⟨hz,out⟩|hz)
  · exact ⟨hz,fun mem => out (sub (inD mem))⟩
  · refine ⟨hsup ?_,fun mem => disjoint_left.mp disj (inD mem) hz⟩
    rw [support_eq_thickening F i Pc.ha]
    exact thickening_subset_of_subset a (capPair_subset_image F i) hz.1

/-- The configuration lies in every sufficiently large ball. -/
theorem exists_support_subset_closedBall (F : SmoothDiskEmbedding d) (i : Fin d) {a : ℝ}
    (ha : 0 < a) (c : Ambient d) :
    ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → (configuration F i a).support ⊆ closedBall c L := by
  rw [support_eq_thickening F i ha]
  obtain ⟨L₁,hL₁⟩ := (F.isCompact_image.isBounded.thickening (δ:=a)).subset_closedBall c
  exact ⟨L₁,fun L hL => hL₁.trans (closedBall_subset_closedBall hL)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.holedBall_annulus_marginal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_sheet_marginal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_cover,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exists_support_subset_closedBall]
      do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
