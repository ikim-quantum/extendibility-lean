import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality

/-! The global marginal on a jointly embedded marked material set is
independent of its surrounding finite window and of its source chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open FiniteSystem ImmersedConstraints Set FiniteEmbeddedWitness
universe u v w z
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (s : Source H P) (g : GlobalState H.siteBasis)
variable {A : Set P} (he : InjOn s.map A)

def embeddedReference : s.RegionState A :=
  let hb := (isCompact_range s.continuous_map).isBounded.subset (image_subset_range s.map A)
  (fromPhysical s he hb).mapState (g.state (H.regionSites (s.map '' A) hb))

theorem reference_window {U : Set E} (hU : Bornology.IsBounded U) (hu : s.map '' A⊆U) :
    (toSource s he hU hu).mapState (g.state (H.regionSites U hU))=embeddedReference s g he := by
  rw [toSource,QChannel.mapState_comp]
  exact congrArg (fromPhysical s he (hU.subset hu)).mapState (g.consistent (H.regionSites_mono _ hU hu))

theorem reference_subset {Y : Set P} (hY : Y⊆A) :
    (s.restriction hY).mapState (embeddedReference s g he)=embeddedReference s g (he.mono hY) := by
  let hb := (isCompact_range s.continuous_map).isBounded.subset (image_subset_range s.map A)
  rw [←reference_window s g he hb Subset.rfl,FiniteEmbeddedWitness.restriction_toSource s he hb Subset.rfl hY]
  exact reference_window s g _ hb _

variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q] (t : Source H Q)
variable (e : SourceEmbedding s t) (A : Set P) (ht : InjOn t.map (e.map '' A))
theorem reference_embedded_parent :
    (e.fromTarget A).mapState (embeddedReference t g ht) =
      embeddedReference s g (FiniteEmbeddedSourceNaturality.source_injOn e A ht) := by
  let hb := (isCompact_range t.continuous_map).isBounded.subset (image_subset_range t.map (e.map '' A))
  let σ := g.state (H.regionSites (t.map '' (e.map '' A)) hb)
  rw [←reference_window t g ht hb Subset.rfl]
  have hh := FiniteEmbeddedSourceNaturality.fromTarget_toSource e A ht hb Subset.rfl σ.val
  exact (show (e.fromTarget A).mapState ((toSource t ht hb Subset.rfl).mapState σ)=
    (toSource s (FiniteEmbeddedSourceNaturality.source_injOn e A ht) hb (FiniteEmbeddedSourceNaturality.source_image_subset e A Subset.rfl)).mapState σ from QState.ext hh).trans (reference_window s g _ hb _)


end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.reference_embedded_parent,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.reference_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
