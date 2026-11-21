import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorSheetTheorem

/-! The exterior annulus readout on an arbitrary compact source.

Let `t` be any source over a compact space `X` and `f` a continuous
section of its physical map over an ambient set `V₀`. For a relative
reference annulus whose selected witness is embedded and mapped into `V₀`,
the completed map of the reference followed by `f` is a sheet lift of the
working source of the annulus into `t` (`sourceSectionLift`). Given a
visible region `Xv`, a witness region `Xw ⊇ Xv` and a protected region
`C ⊆ Xv` of `t` that contain the occurrences selected by `f` over the
annulus, over the image of the selected witness and over the fixed collar,
a state with a spectator on `Xv` that is admissible on `Xw` and has the
marginal of the purification `ψ` on `C` has the marginal of `ψ` on every
set `M` of occurrences in the range of `f` over the annulus
(`annulus_marginal_of_source_section`).

`holedBall_marginal_of_source_section` is the case of a reference on a
holed ball based at the inclusion. The selected witness has no collar over
the fixed outer sphere and lies in the closed ball, so `f` is needed over
the closed ball only. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open TameParameterSpace TameRelative MicroRecipe WorkingCollar SmoothHoledBall
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical MaterialCollar
universe u v
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (t : Source H X)

/-- The occurrences selected by a section over an ambient set. -/
def sectionOccurrences {V₀ : Set (Ambient d)} (f : C(↥V₀,X)) (A : Set (Ambient d)) : Set X :=
  f '' (Subtype.val ⁻¹' A)

omit [NeZero d] [CompactSpace X] in
theorem sectionOccurrences_mono {V₀ : Set (Ambient d)} (f : C(↥V₀,X)) {A B : Set (Ambient d)}
    (h : A ⊆ B) : sectionOccurrences f A ⊆ sectionOccurrences f B :=
  image_mono (preimage_mono h)

omit [NeZero d] in
theorem sectionOccurrences_injOn {V₀ : Set (Ambient d)} (f : C(↥V₀,X))
    (right : ∀ x,t.map (f x)=x.val) (A : Set (Ambient d)) :
    InjOn t.map (sectionOccurrences f A) := by
  rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩ e
  rw [right,right] at e
  exact congrArg f (Subtype.ext e)

omit [NeZero d] in
theorem map_sectionOccurrences_subset {V₀ : Set (Ambient d)} (f : C(↥V₀,X))
    (right : ∀ x,t.map (f x)=x.val) (A : Set (Ambient d)) :
    t.map '' sectionOccurrences f A ⊆ A := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [right]
  exact hx

omit [NeZero d] in
/-- A set of occurrences in the range of the section is the set selected
over its physical image. -/
theorem eq_sectionOccurrences {V₀ : Set (Ambient d)} (f : C(↥V₀,X))
    (right : ∀ x,t.map (f x)=x.val) {M : Set X} (hM : M ⊆ range f) :
    M=sectionOccurrences f (t.map '' M) := by
  apply Subset.antisymm
  · intro k hk
    obtain ⟨x,rfl⟩ := hM hk
    exact ⟨x,⟨f x,hk,right x⟩,rfl⟩
  · rintro _ ⟨x,⟨k,hk,e⟩,rfl⟩
    obtain ⟨y,rfl⟩ := hM hk
    rw [right] at e
    rw [←Subtype.ext e]
    exact hk

section Generic
variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanHalfSpace d) M₀]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M₀] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M₀] [T2Space M₀]
variable {b : SmoothBoundary d M₀ N} {Qr r : ℝ} {fixed : Set N} {U : Set (Ambient d)}
variable (ref : Reference b Qr fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Qr)
local notation "a" => (8*r)
local notation "W" => selectedWitnessRegion b a fixed (2*r)
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)
local notation "J₀" => (Region.collar ref (Region.basePoint ref)).region

/-- **The sheet lift of an annulus through a section of any source.** -/
def sourceSectionLift {V₀ : Set (Ambient d)} (f : C(↥V₀,X)) (right : ∀ x,t.map (f x)=x.val)
    (inV : ref.base.completedMap a '' W ⊆ V₀) :
    SheetLift (workingSource H ref.base a (by positivity)
      (MainScales.constants_working_width_lt hr hs)) t W where
  lift z := f ⟨ref.base.completedMap a z.val,inV ⟨z.val,z.property,rfl⟩⟩
  continuous := f.continuous.comp
    (((ref.base.continuous_completedMap a).comp continuous_subtype_val).subtype_mk _)
  physical z := right _

/-- **The annulus readout on any source through a section.** -/
theorem annulus_marginal_of_source_section {V₀ : Set (Ambient d)} (f : C(↥V₀,X))
    (right : ∀ x,t.map (f x)=x.val)
    (hj : InjOn (ref.base.completedMap a) W) (inV : ref.base.completedMap a '' W ⊆ V₀)
    {Wset Aset Cset : Set (Ambient d)} (hW : ref.base.completedMap a '' W ⊆ Wset)
    (hA : range ref.base.f.map=Aset) (hC : ref.base.f.map '' J₀ ⊆ Cset)
    {c : Ambient d} {L : ℝ} {hQ : 0<Qr} {hL : 4*Qr≤L} (path : RoundTerminalPath ref c L hQ hL)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D⊆U)
    (hWD : ref.base.completedMap a '' W ⊆ D)
    {Xv Xw C : Set X} (hXY : Xv⊆Xw) (hfY : sectionOccurrences f Wset ⊆ Xw)
    (hfX : sectionOccurrences f Aset ⊆ Xv) (hCX : C ⊆ Xv) (hCi : InjOn t.map C)
    (hCD : t.map '' C ⊆ D) (hfC : sectionOccurrences f Cset ⊆ C)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
    (τ : QState (P × t.RegionBasis Xv))
    (hτ : τ∈(constraints t (BallDataOn.ofFiniteState hU σ) Xw r
      (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
        (t.regionSites_mono hXY))
    (hprotect : ((t.restriction hCX).ancilla P).mapState τ=
      ((toSource t hCi hD hCD).ancilla P).mapState ψ)
    {M : Set X} (hMf : M ⊆ range f) (hMA : t.map '' M ⊆ Aset) (hMX : M ⊆ Xv)
    (hM : InjOn t.map M) (hMD : t.map '' M ⊆ D) :
    ((t.restriction hMX).ancilla P).mapState τ=((toSource t hM hD hMD).ancilla P).mapState ψ := by
  let j := sourceSectionLift t ref hr hs f right inV
  have hy : range j.lift ⊆ Xw := by
    rintro _ ⟨z,rfl⟩
    exact hfY (mem_image_of_mem f (show ref.base.completedMap a z.val∈Wset from
      hW ⟨z.val,z.property,rfl⟩))
  have hx : range (j.restrict vW).lift ⊆ Xv := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hxz⟩ := z.property
    refine hfX (mem_image_of_mem f (show ref.base.completedMap a z.val∈Aset from ?_))
    rw [←hA,←hxz,ref.base.completedMap_original]
    exact mem_range_self x
  have hcap : range ((j.restrict vW).restrict (original_image_subset_visible a J₀)).lift ⊆ C := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hxJ,hxz⟩ := z.property
    refine hfC (mem_image_of_mem f (show ref.base.completedMap a z.val∈Cset from ?_))
    rw [←hxz,ref.base.completedMap_original]
    exact hC ⟨x,hxJ,rfl⟩
  have main := host_marginal_on_marked ref hr hs t hXY hCX j hj hy hx hcap path hU σ hmicro
    hsmall hguard hσ hD hDU hWD hCi hCD P ψ hm τ hτ hprotect
  have hMK : M ⊆ range (j.restrict vW).lift := by
    intro k hk
    obtain ⟨x,rfl⟩ := hMf hk
    have mem : x.val∈range ref.base.f.map := hA ▸ hMA ⟨f x,hk,right x⟩
    obtain ⟨m,hm'⟩ := mem
    refine ⟨⟨original b a m,⟨m,rfl⟩⟩,?_⟩
    change f ⟨ref.base.completedMap a (original b a m),_⟩=f x
    exact congrArg f (Subtype.ext (show ref.base.completedMap a (original b a m)=x.val by
      rw [ref.base.completedMap_original,hm']))
  have e := congrArg ((t.restriction hMK).ancilla P).mapState main
  rw [Source.restriction_trans_ancilla,restriction_toSource_ancilla] at e
  exact e

end Generic

/-- **The readout on a holed ball through a section of any source.** For
every reference on the holed ball based at the inclusion, with fixed
collar the outer shell and a round terminal path. -/
def HoledBallSourceReadout {V₀ : Set (Ambient d)} (f : C(↥V₀,X)) {g : Ambient d → ℝ}
    {wv L : ℝ} {c : Ambient d} (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
    (hhole : {z | g z ≤ wv} ⊆ ball c L) (reg : ∀ z, g z=wv → 0 < ‖fderiv ℝ g z‖) (Qr r : ℝ) :
    Prop :=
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
      (_ : closedBall c L ⊆ D) {Xv Xw C : Set X} (hXY : Xv ⊆ Xw)
      (_ : sectionOccurrences f (closedBall c L) ⊆ Xw)
      (_ : sectionOccurrences f (closedBall c L \ {z | g z < wv}) ⊆ Xv)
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
      {M : Set X} (_ : M ⊆ range f) (_ : t.map '' M ⊆ closedBall c L \ {z | g z < wv})
      (hMX : M ⊆ Xv) (hM : InjOn t.map M) (hMD : t.map '' M ⊆ D),
      ((t.restriction hMX).ancilla P).mapState τ=((toSource t hM hD hMD).ancilla P).mapState ψ

/-- **The readout on a holed ball from the normal strip and the placement
of the witness in the domain of the section.** -/
theorem holedBall_marginal_of_source_section {V₀ : Set (Ambient d)} (f : C(↥V₀,X))
    (right : ∀ x,t.map (f x)=x.val) {g : Ambient d → ℝ} {wv L Qr r : ℝ} {c : Ambient d}
    (hg : ContDiff ℝ ∞ g) (hL : 0 < L) (hhole : {z | g z ≤ wv} ⊆ ball c L)
    (reg : ∀ z, g z=wv → 0 < ‖fderiv ℝ g z‖)
    (hstrip : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=wv} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioc (-(2*r)) 0))
    (room : ∀ p∈closedBall c L, (wv ≤ g p ∨ ∃ q, g q=wv ∧ dist p q < 2*r) → p∈V₀) :
    HoledBallSourceReadout.{u,v} t f hg hL hhole reg Qr r := by
  let hreg := fun z : {z : Ambient d | g z=wv} => reg _ z.property
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let := source_isManifold hg hL hhole hreg
  let := boundary_isManifold hg hL hhole hreg
  let : CompactSpace (Source g wv c L) := isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
  intro ref hbase hcollar hr hs hQ hscale path U hU σ micro hmicro hsmall hguard hσ D hD hDU hLD
    Xv Xw C hXY hfY hfX hCX hCi hCD hfC P _ _ ψ hm τ hτ hprotect M hMf hMA hMX hM hMD
  obtain ⟨hj,himg⟩ := selected_completion_of_missing_strip hg hL hhole reg hstrip (8*r) ref.base
    hbase
  have inV : ref.base.completedMap (8*r) ''
      selectedWitnessRegion (immersedRegion hg hL hhole hreg).boundary (8*r)
        (outerBoundary g wv c L) (2*r) ⊆ V₀ := by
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
  exact annulus_marginal_of_source_section t ref hr hs f right hj inV himg hA hC path hU σ hmicro
    hsmall hguard hσ hD hDU (himg.trans hLD) hXY hfY hfX hCX hCi hCD hfC P ψ hm τ hτ hprotect hMf
    hMA hMX hM hMD

end ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.sourceSectionLift,
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.annulus_marginal_of_source_section,
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.holedBall_marginal_of_source_section]
      do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
