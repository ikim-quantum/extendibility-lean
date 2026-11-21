import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorAnnulus
import ExtendibilityPaper.SectionNine.MergingBufferedBallMarginal
import ExtendibilityPaper.SectionNine.ReversePhysicalSheetLabels
import ExtendibilityPaper.SectionNine.ReversePhysicalSelected

/-! The exterior readout on the selected sheet.

Let `f` be a continuous section of the physical map of a glued bridge over
an ambient set `V`. For a relative reference annulus whose selected
witness is embedded and mapped into `V`, composing its completed map with
`f` is a sheet lift of the working source of the annulus into the bridge.
The fixed-boundary comparison then applies: a state of the bridge with a
spectator that is admissible on an enclosure `Y` of the lifted witness,
and agrees with the purification of the host on the lifted fixed collar,
agrees with that purification on the selected occurrences of every subset
of the annulus.

`holedBall_annulus_marginal` specializes this to a reference on a holed
ball based at the inclusion: the embedding of the witness and its
placement in `V` are derived from the normal strip of the hole, and the
fixed collar is the outer shell of width `Qr`. No collar is added outside
the outer sphere, and the purification is a state on `P × D` for a
bounded `D` containing the closed ball only. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical
universe u
variable {d : ℕ} [NeZero d] {T S K Wn D₀ : Set (Ambient d)} {r₀ : ℝ}
    (Q : Overlap T S K Wn D₀ r₀) (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The occurrences selected by a section over an ambient set. -/
def selectedOccurrences {V : Set (Ambient d)} (f : C(↥V,Q.Bridge)) (A : Set (Ambient d)) :
    Set Q.Bridge := f '' (Subtype.val ⁻¹' A)

theorem selectedOccurrences_mono {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    {A B : Set (Ambient d)} (h : A ⊆ B) : selectedOccurrences Q f A ⊆ selectedOccurrences Q f B :=
  image_mono (preimage_mono h)

theorem selectedOccurrences_injOn {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) (A : Set (Ambient d)) :
    InjOn (physicalSource Q H).map (selectedOccurrences Q f A) := by
  rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩ e
  change Q.phys (f x)=Q.phys (f y) at e
  rw [right,right] at e
  exact congrArg f (Subtype.ext e)

theorem phys_selectedOccurrences_subset {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) (A : Set (Ambient d)) :
    (physicalSource Q H).map '' selectedOccurrences Q f A ⊆ A := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change Q.phys (f x)∈A
  rw [right]
  exact hx

section Generic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Qr r : ℝ} {fixed : Set N} {U : Set (Ambient d)}
variable (ref : Reference b Qr fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Qr)
local notation "a" => (8*r)
local notation "W" => selectedWitnessRegion b a fixed (2*r)
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)
local notation "J₀" => (Region.collar ref (Region.basePoint ref)).region
local notation "t" => physicalSource Q H

/-- **The sheet lift of an annulus through a section.** The completed map
of the reference followed by the section. -/
def sectionLift {V : Set (Ambient d)} (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (inV : ref.base.completedMap a '' W ⊆ V) :
    SheetLift (workingSource H ref.base a (by positivity)
      (MainScales.constants_working_width_lt hr hs)) t W where
  lift z := f ⟨ref.base.completedMap a z.val,inV ⟨z.val,z.property,rfl⟩⟩
  continuous := f.continuous.comp
    (((ref.base.continuous_completedMap a).comp continuous_subtype_val).subtype_mk _)
  physical z := right _

/-- **The annulus readout through a section.** -/
theorem annulus_marginal_of_section {V : Set (Ambient d)} (f : C(↥V,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val)
    (hj : InjOn (ref.base.completedMap a) W) (inV : ref.base.completedMap a '' W ⊆ V)
    {Wset Aset Cset : Set (Ambient d)} (hW : ref.base.completedMap a '' W ⊆ Wset)
    (hA : range ref.base.f.map=Aset) (hC : ref.base.f.map '' J₀ ⊆ Cset)
    {c : Ambient d} {L : ℝ} {hQ : 0<Qr} {hL : 4*Qr≤L} (path : RoundTerminalPath ref c L hQ hL)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D⊆U)
    (hWD : ref.base.completedMap a '' W ⊆ D) (hCD : Cset ⊆ D)
    {X Y : Set Q.Bridge} (hXY : X⊆Y) (hfY : selectedOccurrences Q f Wset ⊆ Y)
    (hfX : selectedOccurrences Q f Aset ⊆ X) (hCX : selectedOccurrences Q f Cset ⊆ X)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
    (γ : QState (P × (t).RegionBasis X))
    (hγ : γ∈(constraints t (BallDataOn.ofFiniteState hU σ) Y r
      (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
        ((t).regionSites_mono hXY))
    (hprotect : (((t).restriction hCX).ancilla P).mapState γ=
      ((toSource t (selectedOccurrences_injOn Q H f right Cset) hD
        ((phys_selectedOccurrences_subset Q H f right Cset).trans hCD)).ancilla P).mapState ψ)
    {J : Set (Ambient d)} (hJ : J ⊆ Aset) (hJD : J ⊆ D) :
    ∃ hJX : selectedOccurrences Q f J ⊆ X,
      (((t).restriction hJX).ancilla P).mapState γ=
        ((toSource t (selectedOccurrences_injOn Q H f right J) hD
          ((phys_selectedOccurrences_subset Q H f right J).trans hJD)).ancilla P).mapState ψ := by
  let j := sectionLift Q H ref hr hs f right inV
  have hy : range j.lift ⊆ Y := by
    rintro _ ⟨z,rfl⟩
    exact hfY (mem_image_of_mem f (show ref.base.completedMap a z.val∈Wset from
      hW ⟨z.val,z.property,rfl⟩))
  have hx : range (j.restrict vW).lift ⊆ X := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hxz⟩ := z.property
    refine hfX (mem_image_of_mem f (show ref.base.completedMap a z.val∈Aset from ?_))
    rw [←hA,←hxz,ref.base.completedMap_original]
    exact mem_range_self x
  have hcap : range ((j.restrict vW).restrict (original_image_subset_visible a J₀)).lift ⊆
      selectedOccurrences Q f Cset := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hxJ,hxz⟩ := z.property
    refine mem_image_of_mem f (show ref.base.completedMap a z.val∈Cset from ?_)
    rw [←hxz,ref.base.completedMap_original]
    exact hC ⟨x,hxJ,rfl⟩
  have main := host_marginal_on_marked ref hr hs t hXY hCX j hj hy hx hcap path hU σ hmicro
    hsmall hguard hσ hD hDU hWD (selectedOccurrences_injOn Q H f right Cset)
    ((phys_selectedOccurrences_subset Q H f right Cset).trans hCD) P ψ hm γ hγ hprotect
  have hJK : selectedOccurrences Q f J ⊆ range (j.restrict vW).lift := by
    rintro _ ⟨x,hxJ,rfl⟩
    have mem : x.val∈range ref.base.f.map := hA ▸ hJ hxJ
    obtain ⟨m,hm'⟩ := mem
    refine ⟨⟨original b a m,⟨m,rfl⟩⟩,?_⟩
    change f ⟨ref.base.completedMap a (original b a m),_⟩=f x
    exact congrArg f (Subtype.ext (show ref.base.completedMap a (original b a m)=x.val by
      rw [ref.base.completedMap_original,hm']))
  refine ⟨hJK.trans hx,?_⟩
  have e := congrArg (((t).restriction hJK).ancilla P).mapState main
  rw [Source.restriction_trans_ancilla,restriction_toSource_ancilla] at e
  exact e

end Generic

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.sectionLift,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.annulus_marginal_of_section] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
