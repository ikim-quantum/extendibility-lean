import ExtendibilityPaper.SectionNine.ReversePhysicalApplication
import ExtendibilityPaper.Quantum.ImmersedSourceSections

/-! Pull the relative gluing theorem's positive extension back to the
particular annular sheet on which the fixed-boundary comparison is made.
Only the selected witness needs to occur in the glued host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ImmersedConstraints FiniteEmbeddedWitness
universe u v p q
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type p} [TopologicalSpace P] [CompactSpace P]
variable {T : Type q} [TopologicalSpace T] [CompactSpace T]
variable {s : Source H P} {t : Source H T} {W : Set P}

/-- A continuous choice of the retained sheet in a possibly self-intersecting
singly glued host. It is defined only on the actual selected witness. -/
structure SheetLift (s : Source H P) (t : Source H T) (W : Set P) where
  lift : W → T
  continuous : Continuous lift
  physical : ∀ x, t.map (lift x)=s.map x.val

namespace SheetLift
variable (j : SheetLift s t W) (hw : InjOn s.map W)

omit [ProperSpace E] [CompactSpace P] [CompactSpace T] in
include hw in
theorem injOn_image : InjOn t.map (range j.lift) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  rw [j.physical,j.physical] at he
  exact congrArg j.lift (Subtype.ext (hw x.property y.property he))

omit [ProperSpace E] [CompactSpace P] [CompactSpace T] in
theorem image_subset : s.map '' W⊆t.map '' range j.lift := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨j.lift ⟨x,hx⟩,mem_range_self _,j.physical _⟩

omit [ProperSpace E] [CompactSpace P] in
private theorem bounded : Bornology.IsBounded (t.map '' range j.lift) :=
  (isCompact_range t.continuous_map).isBounded.subset (image_subset_range ..)

/-- A physical channel from the full singly glued host witness to the
annular sheet in its own occurrence coordinates. -/
def channel (hw : InjOn s.map W) {Y : Set T} (hy : range j.lift⊆Y) : QChannel (t.RegionBasis Y) (s.RegionBasis W) :=
  (toSource s hw j.bounded j.image_subset).comp ((toPhysical t (j.injOn_image hw) j.bounded).comp
    (t.restriction hy))

theorem consistent {Y : Set T} (hy : range j.lift⊆Y) {U : Set E} {R r : ℝ}
    (data : BallDataOn H U R) (hr : r≤R) (ρ : t.RegionState Y) (hρ : IsConsistentOn t data Y r hr ρ) :
    IsConsistentOn s data W r hr ((j.channel hw hy).mapState ρ) := by
  let η := (t.restriction hy).mapState ρ
  have hη := IsConsistentOn.restrict t data hρ hy
  let ζ := (toPhysical t (j.injOn_image hw) j.bounded).mapState η
  rw [isConsistentOn_iff_reference_equations]
  intro z
  let liftBall (x : ball z.center r) := j.lift ⟨z.branch.section x,z.patch_subset ⟨x,rfl⟩⟩
  let branch := BallSection.ofContinuousSection t z.center r liftBall
    (j.continuous.comp (z.branch.continuous_section.subtype_mk _))
    (fun x => (j.physical _).trans (z.branch.right_inverse x))
  have hin : branch.patch⊆range j.lift := by
    rintro _ ⟨x,rfl⟩
    exact mem_range_self _
  have he := hη.reference_equation t data ⟨z.center,branch,hin,z.data_admitted⟩
  apply QState.ext
  change z.branch.toPhysical.toLinearMap ((s.restriction z.patch_subset).toLinearMap
    ((toSource s hw j.bounded j.image_subset).toLinearMap ζ.val)) = _
  rw [branch_readout s hw (j.bounded.subset j.image_subset),
    toPhysical_toSource_operator]
  have hb := branch_readout t (j.injOn_image hw) j.bounded branch hin η.val
  exact (FiniteSystem.restriction_comp (H:=H.siteBasis)
    (H.regionSites_mono _ _ j.image_subset)
    (H.regionSites_mono _ _ (branch_ball_subset s z.branch z.patch_subset)) ζ.val).trans
    (hb.symm.trans (congrArg QState.val he))

/-- A joint glued extension gives a positive annular witness preserving
all spectator correlations and satisfying every selected ball test. -/
theorem consistent_with_ancilla {Y : Set T} (hy : range j.lift⊆Y) {U : Set E} {R r : ℝ}
    (data : BallDataOn H U R) (hr : r≤R) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis Y))
    (hρ : IsConsistentOn t data Y r hr ((QChannel.traceLeft A _).mapState ρ)) :
    IsConsistentOn s data W r hr ((QChannel.traceLeft A _).mapState
      (((j.channel hw hy).ancilla A).mapState ρ)) := by
  have e : (QChannel.traceLeft A _).mapState (((j.channel hw hy).ancilla A).mapState ρ)=
      (j.channel hw hy).mapState ((QChannel.traceLeft A _).mapState ρ) :=
    QState.ext (FiniteSystem.ancilla_traceLeft (j.channel hw hy) ρ.val)
  rw [e]
  exact j.consistent hw hy data hr _ hρ


/-- Restriction of the same retained sheet to a visible subregion. -/
def restrict {V : Set P} (hv : V⊆W) : SheetLift s t V where
  lift x := j.lift ⟨x.val,hv x.property⟩
  continuous := j.continuous.comp (continuous_subtype_val.subtype_mk _)
  physical x := j.physical ⟨x.val,hv x.property⟩

omit [ProperSpace E] [CompactSpace P] [CompactSpace T] in
theorem range_restrict {V : Set P} (hv : V⊆W) : range (j.restrict hv).lift ⊆ range j.lift := by
  rintro _ ⟨x,rfl⟩
  exact mem_range_self _

omit [ProperSpace E] [CompactSpace P] [CompactSpace T] in
/-- A retained embedded piece of the host determines the lift uniquely on
the selected witness. Different sheets of the host outside this piece may
have the same physical positions. -/
theorem exists_of_embedded_piece (K : Set T) (he : IsEmbedding (fun z : K => t.map z.val))
    {V : Set P} (hv : V⊆W) {X Y : Set T}
    (hwK : s.map '' W⊆t.map '' (K∩Y)) (hvK : s.map '' V⊆t.map '' (K∩X)) :
    ∃ j : SheetLift s t W, range j.lift⊆Y ∧ range (j.restrict hv).lift⊆X := by
  have ha (z : W) : ∃ y : K, y.val∈Y ∧ t.map y.val=s.map z.val := by
    obtain ⟨y,hy,heq⟩ := hwK (mem_image_of_mem _ z.property)
    exact ⟨⟨y,hy.1⟩,hy.2,heq⟩
  choose k hY hk using ha
  have hkcont : Continuous k := by
    apply he.continuous_iff.mpr
    exact (s.continuous_map.comp continuous_subtype_val).congr fun z => (hk z).symm
  let j : SheetLift s t W := ⟨fun z => (k z).val,continuous_subtype_val.comp hkcont,hk⟩
  refine ⟨j,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hY x
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,heq⟩ := hvK (mem_image_of_mem _ x.property)
    let z : W := ⟨x.val,hv x.property⟩
    have hky : k z=⟨y,hy.1⟩ := he.injective ((hk z).trans heq.symm)
    change (k z).val∈X
    rw [hky]
    exact hy.2

/-- The selected-witness channel and the visible gluing readout commute
with both partial traces, including on entangled spectator states. -/
theorem restriction_channel {V : Set P} (hv : V⊆W) {X Y : Set T} (hXY : X⊆Y)
    (hy : range j.lift⊆Y) (hx : range (j.restrict hv).lift⊆X)
    (Z : Operator (t.RegionBasis Y)) :
    (s.restriction hv).toLinearMap ((j.channel hw hy).toLinearMap Z)=
    ((j.restrict hv).channel (hw.mono hv) hx).toLinearMap ((t.restriction hXY).toLinearMap Z) := by
  let k := j.restrict hv
  have hkw : range k.lift⊆range j.lift := j.range_restrict hv
  let η := (t.restriction hy).toLinearMap Z
  have he : (t.restriction hx).toLinearMap ((t.restriction hXY).toLinearMap Z)=
      (t.restriction hkw).toLinearMap η := by
    exact (FiniteSystem.restriction_comp (H:=t.localBasis) _ _ Z).trans
      (FiniteSystem.restriction_comp (H:=t.localBasis) _ _ Z).symm
  change (s.restriction hv).toLinearMap ((toSource s hw j.bounded j.image_subset).toLinearMap
    ((toPhysical t (j.injOn_image hw) j.bounded).toLinearMap η))=
      (toSource s (hw.mono hv) k.bounded k.image_subset).toLinearMap
      ((toPhysical t (k.injOn_image (hw.mono hv)) k.bounded).toLinearMap
        ((t.restriction hx).toLinearMap ((t.restriction hXY).toLinearMap Z)))
  rw [he,restriction_toSource_operator]
  rw [nested_readout t (j.injOn_image hw) j.bounded hkw k.bounded,
    FiniteEmbeddedReferenceWindow.toSource_restrict_operator]

theorem channel_mem_informationConvexWithAncilla {V : Set P} (hv : V⊆W)
    {X Y : Set T} (hXY : X⊆Y) (hy : range j.lift⊆Y) (hx : range (j.restrict hv).lift⊆X)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hr : r≤R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis X))
    (hρ : ρ ∈ (constraints t data Y r hr).informationConvexWithAncilla A (t.regionSites_mono hXY)) :
    (((j.restrict hv).channel (hw.mono hv) hx).ancilla A).mapState ρ ∈
      (constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hv) := by
  obtain ⟨γ,hγ,rfl⟩ := hρ
  refine ⟨((j.channel hw hy).ancilla A).mapState γ,j.consistent_with_ancilla hw hy data hr A γ hγ,?_⟩
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (j.restriction_channel hw hv hXY hy hx
    (Matrix.bipartiteBlock γ.val a b)) x) y

end SheetLift
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift.channel_mem_informationConvexWithAncilla do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
