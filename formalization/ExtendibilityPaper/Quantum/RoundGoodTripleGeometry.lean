import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource
import ExtendibilityPaper.Quantum.ImmersedSourceComposition
import ExtendibilityPaper.Quantum.RoundFiniteAnnulusReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollarSubsource

/-!
# Geometric inputs for the round good-triple assembly

This interface records buffered paths, actual occurrence inclusions, and
the physical labels of the two copies in an actual compact doubled source.
Its fields contain no state, consistency certificate, channel, recovery, or
quantum readout equality. Only the original host is identified with Double;
the unused working completions of the subannuli are not mapped into Double.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundGoodTripleGeometry
open Geometry Geometry.RoundAnnulus Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteLocalAxioms
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (U : Set (Ambient d))
private theorem eight_nonneg {t : ℝ} (ht : 0<t) : 0≤8*t := by linarith

/-- The original reference window, before adding any data-domain buffer. -/
abbrev windowSites : Finset H.Site := H.regionSites (closedBall center L) isBounded_closedBall

/-- One embedded subannulus in the common immersed host. All inclusions use
actual completed-source points, rather than just their physical images. -/
structure Subannulus
    (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
    (host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U) where
  point : BufferedRegion (terminalReference d center L R hR hL) (8*r) U
  path : Path point ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩
  embedding : SourceEmbedding
    (workingSource H point.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale))
    (workingSource H host.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale))
  isEmbedding : IsEmbedding embedding.map
  visible : embedding.map '' visibleRegion (boundary d) (8*r) ⊆ visibleRegion (boundary d) (8*r)
  selected : embedding.map '' selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⊆
    selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)
  collar : PhysicalFixedCollarSubsource.hostCollar (terminalReference d center L R hR hL)
      point.val embedding =
    original (boundary d) (8*r) '' (Region.collar (terminalReference d center L R hR hL) host.val).region
  physical_injective : InjOn (workingSource H point.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale)).map
    (selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r))
  physical_window : (workingSource H point.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale)).map ''
    selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⊆ closedBall center L

namespace Subannulus
variable {H center L R hR hL hr hscale U}
variable {hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r)}
variable {host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U}
variable (Y : Subannulus H center L R hR hL hr hscale U hbuffer host)

/-- The original Y inclusion is derived from its actual visible containment. -/
def originalEmbedding : SourceEmbedding (originalSource H Y.point.val.val)
    (originalSource H host.val.val) :=
  SelectedOriginalSubsource.embedding Y.embedding Y.visible

/-- Physical injectivity of the original subannulus follows from that of
its selected witness and is not an additional field. -/
theorem original_physical_injective : Function.Injective Y.point.val.val.f.map := by
  intro x y hxy
  apply original_injective (boundary d) (8*r)
  apply Y.physical_injective
  · exact visibleRegion_subset_selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⟨x,rfl⟩
  · exact visibleRegion_subset_selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⟨y,rfl⟩
  · change Y.point.val.val.completedMap (8*r) (original (boundary d) (8*r) x) =
      Y.point.val.val.completedMap (8*r) (original (boundary d) (8*r) y)
    simpa only [Y.point.val.val.completedMap_original] using hxy

/-- The original subannulus stays in the same finite physical window. -/
theorem original_image_subset_window :
    (originalSource H Y.point.val.val).map '' univ ⊆ closedBall center L := by
  rintro _ ⟨x,_,rfl⟩
  exact Y.physical_window ⟨original (boundary d) (8*r) x,
    visibleRegion_subset_selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⟨x,rfl⟩,
    Y.point.val.val.completedMap_original (8*r) x⟩

end Subannulus

variable {D₁ D₂ seam : Set (Ambient d)} [CompactSpace D₁] [CompactSpace D₂]
variable (hseam : IsClosed seam) (hne : seam.Nonempty) (hseam₁ : seam⊆D₁) (hseam₂ : seam⊆D₂)
variable (hrel : IsOpen ((Subtype.val : ↥(D₁ ∩ D₂) → Ambient d) ⁻¹' seam))
local instance doubledCompact : CompactSpace (DoubledCompactSource.Source D₁ D₂ seam) :=
  DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
variable (cfg : Configuration H.Site)

/-- The remaining geometry of an actual round good triple. The exterior
spectator sites are exactly W₀ minus the unchanged configuration support. -/
structure Data where
  terminal_buffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r)
  host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U
  host_path : Path host ⟨Region.basePoint (terminalReference d center L R hR hL),terminal_buffer⟩
  left : Subannulus H center L R hR hL hr hscale U terminal_buffer host
  right : Subannulus H center L R hR hL hr hscale U terminal_buffer host
  hostEmbedding : SourceEmbedding (originalSource H host.val.val)
    (DoubledOccurrenceReadout.source H hseam hne hseam₁ hseam₂ hrel)
  host_surjective : Function.Surjective hostEmbedding.map
  copies : DoubledFiniteSourceRecovery.Actual.CopyGeometry H hseam hne hseam₁ hseam₂ hrel
    cfg (windowSites H center L)
  support_subset : cfg.support ⊆ windowSites H center L
  left_labels : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C),
    H.position i ∈ (originalSource H left.point.val.val).map '' univ
  right_labels : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D),
    H.position i ∈ (originalSource H right.point.val.val).map '' univ
  left_copy : ∀ (i : ↥((windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C)))
      (x : Geometry.RoundAnnulus.Source d), left.point.val.val.f.map x = H.position i.val →
    hostEmbedding.map (SelectedOriginalSubsource.originalMap left.embedding x) =
      copies.leftMap ⟨H.position i.val,copies.left i.val i.property⟩
  right_copy : ∀ (i : ↥((windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D)))
      (x : Geometry.RoundAnnulus.Source d), right.point.val.val.f.map x = H.position i.val →
    hostEmbedding.map (SelectedOriginalSubsource.originalMap right.embedding x) =
      copies.rightMap ⟨H.position i.val,copies.right i.val i.property⟩

namespace Data
variable (g : Data H center L R hR hL hr hscale U hseam hne hseam₁ hseam₂ hrel cfg)

/-- The host occurrence inclusion is a bijection onto the actual Double. -/
theorem host_bijective : Function.Bijective g.hostEmbedding.map :=
  ⟨g.hostEmbedding.injective,g.host_surjective⟩

include g in
/-- The left selected physical labels are contained in the original window. -/
theorem left_labels_subset : (windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C) ⊆
    windowSites H center L :=
  Finset.union_subset Finset.sdiff_subset (cfg.output_subset.trans g.support_subset)

include g in
/-- The right selected physical labels use the same original window. -/
theorem right_labels_subset : (windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D) ⊆
    windowSites H center L :=
  Finset.union_subset Finset.sdiff_subset (cfg.cd_subset.trans g.support_subset)

/-- This composite uses only the original left subannulus, not its completion. -/
def leftComposite : SourceEmbedding (originalSource H g.left.point.val.val)
    (DoubledOccurrenceReadout.source H hseam hne hseam₁ hseam₂ hrel) :=
  g.left.originalEmbedding.comp g.hostEmbedding

/-- The corresponding original right inclusion into the same actual Double. -/
def rightComposite : SourceEmbedding (originalSource H g.right.point.val.val)
    (DoubledOccurrenceReadout.source H hseam hne hseam₁ hseam₂ hrel) :=
  g.right.originalEmbedding.comp g.hostEmbedding

end Data
end ExtendibilityPaper.RoundGoodTripleGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundGoodTripleGeometry.windowSites,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.originalEmbedding,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.original_physical_injective,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.original_image_subset_window,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.host_bijective,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.left_labels_subset,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.right_labels_subset,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.leftComposite,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.rightComposite] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
