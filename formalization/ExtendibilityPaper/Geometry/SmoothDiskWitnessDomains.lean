import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.ThickeningFrontier
import ExtendibilityPaper.Geometry.DoubledSourceLocal

/-!
# The native doubled source of the smooth-disk recipe

The two physical pieces are complements of the hemisphere neighborhoods
inside an outer compact region. They are glued exactly along the exterior
shell. The overlap away from the shell is proved closed, so the literal
doubled source has a locally injective physical map. The retained copies of
the configuration's interior are distinct. Smooth atlas and annulus topology
are not asserted by this topological construction.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The full BCDE support is exactly the open neighborhood of the physical
disk, with the boundary and interior identifications proved from the map. -/
theorem configuration_support_eq_thickening {a : ℝ} (ha : 0 < a) :
    (F.configuration i a).support = thickening a F.image := by
  rw [F.configuration_support, F.boundaryMap_range_eq_frontier]
  exact (thickening_eq_interior_union_frontier F.isCompact_image ha).symm

/-- The first physical piece retains the lower-side readout. -/
def upperComplement (X₀ : Set (Ambient d)) (w : ℝ) : Set (Ambient d) :=
  X₀ \ thickening w (F.upperPatch i)

/-- The second physical piece retains the upper-side readout. -/
def lowerComplement (X₀ : Set (Ambient d)) (w : ℝ) : Set (Ambient d) :=
  X₀ \ thickening w (F.lowerPatch i)

variable (X₀ : Set (Ambient d)) (w : ℝ)

/-- The portion identified across the two native source copies. -/
def outerShell : Set (Ambient d) := X₀ \ thickening w F.image

theorem isClosed_upperComplement (hX : IsClosed X₀) : IsClosed (F.upperComplement i X₀ w) :=
  hX.sdiff isOpen_thickening

theorem isClosed_lowerComplement (hX : IsClosed X₀) : IsClosed (F.lowerComplement i X₀ w) :=
  hX.sdiff isOpen_thickening

theorem isClosed_outerShell (hX : IsClosed X₀) : IsClosed (F.outerShell X₀ w) :=
  hX.sdiff isOpen_thickening

theorem isCompact_upperComplement (hX : IsCompact X₀) : IsCompact (F.upperComplement i X₀ w) :=
  hX.diff isOpen_thickening

theorem isCompact_lowerComplement (hX : IsCompact X₀) : IsCompact (F.lowerComplement i X₀ w) :=
  hX.diff isOpen_thickening

theorem outerShell_subset_upperComplement : F.outerShell X₀ w ⊆ F.upperComplement i X₀ w :=
  sdiff_subset_sdiff (Subset.refl _) (thickening_subset_of_subset w (F.upperPatch_subset_image i))

theorem outerShell_subset_lowerComplement : F.outerShell X₀ w ⊆ F.lowerComplement i X₀ w :=
  sdiff_subset_sdiff (Subset.refl _) (thickening_subset_of_subset w (F.lowerPatch_subset_image i))

theorem upperComplement_inter_lowerComplement :
    F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w =
      X₀ \ thickening w (range F.boundaryMap) := by
  rw [← F.lowerPatch_union_upperPatch i, thickening_union]
  ext x
  simp only [upperComplement, lowerComplement, mem_inter_iff, mem_sdiff, mem_union]
  tauto

/-- The unshared overlap is a closed physical region. The equality uses
the actual disk frontier, rather than a separation assumption. -/
theorem unshared_overlap_eq (hw : 0 < w) :
    (F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) \ F.outerShell X₀ w =
      (X₀ ∩ F.image) \ thickening w (range F.boundaryMap) := by
  rw [F.upperComplement_inter_lowerComplement]
  have hdecomp : thickening w F.image =
      interior F.image ∪ thickening w (range F.boundaryMap) := by
    rw [F.boundaryMap_range_eq_frontier]
    exact thickening_eq_interior_union_frontier F.isCompact_image hw
  ext x
  constructor
  · rintro ⟨⟨hxX,hxb⟩,hxG⟩
    have hxK : x ∈ thickening w F.image := by
      by_contra hnot
      exact hxG ⟨hxX,hnot⟩
    rw [hdecomp] at hxK
    rcases hxK with hxi | hxt
    · exact ⟨⟨hxX,interior_subset hxi⟩,hxb⟩
    · exact (hxb hxt).elim
  · rintro ⟨⟨hxX,hxK⟩,hxb⟩
    refine ⟨⟨hxX,hxb⟩,?_⟩
    intro hxG
    exact hxG.2 (self_subset_thickening hw _ hxK)

theorem isClosed_unshared_overlap (hw : 0 < w) (hX : IsClosed X₀) :
    IsClosed ((F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) \ F.outerShell X₀ w) := by
  rw [F.unshared_overlap_eq i X₀ w hw]
  exact (hX.inter F.isClosed_image).sdiff isOpen_thickening

/-- The native doubled source, retaining separate physical occurrences. -/
abbrev DoubleSource := DoubledCompactSource.Source
  (F.upperComplement i X₀ w) (F.lowerComplement i X₀ w) (F.outerShell X₀ w)

def doublePhysical : F.DoubleSource i X₀ w → Ambient d :=
  DoubledCompactSource.physical _ _ _

theorem compactSpace_doubleSource (hX : IsCompact X₀) : CompactSpace (F.DoubleSource i X₀ w) :=
  DoubledCompactSource.compactSpace_source
    (F.isCompact_upperComplement i X₀ w hX) (F.isCompact_lowerComplement i X₀ w hX)

/-- The constructed physical map is locally injective. Only nonemptiness
of the exterior shell remains to be supplied by the choice of outer ball. -/
theorem doublePhysical_isLocallyInjective (hw : 0 < w) (hX : IsClosed X₀)
    (hG : (F.outerShell X₀ w).Nonempty) : IsLocallyInjective (F.doublePhysical i X₀ w) :=
  DoubledCompactSource.physical_isLocallyInjective_of_isClosed_difference
    (F.isClosed_outerShell X₀ w hX) hG
    (F.outerShell_subset_upperComplement i X₀ w)
    (F.outerShell_subset_lowerComplement i X₀ w)
    (F.isClosed_unshared_overlap i X₀ w hw hX)

theorem finite_doublePhysical_fiber (x : Ambient d) :
    Finite {z : F.DoubleSource i X₀ w // F.doublePhysical i X₀ w z = x} :=
  DoubledCompactSource.finite_physical_fiber x

/-- The smaller witness construction keeps two disjoint source copies of
the actual `C` region, even though they have the same physical image. -/
theorem disjoint_configuration_C_copies {a : ℝ} (hw : 0 < w)
    (hX : IsClosed X₀) (hG : (F.outerShell X₀ w).Nonempty) :
    Disjoint
      (DoubledCompactSource.left (F.upperComplement i X₀ w) (F.lowerComplement i X₀ w)
        (F.outerShell X₀ w) '' (Subtype.val ⁻¹' (F.configuration i a).C))
      (DoubledCompactSource.right (F.upperComplement i X₀ w) (F.lowerComplement i X₀ w)
        (F.outerShell X₀ w) '' (Subtype.val ⁻¹' (F.configuration i a).C)) := by
  apply DoubledCompactSource.disjoint_copies_of_disjoint
    (F.isClosed_outerShell X₀ w hX) hG
  apply disjoint_left.mpr
  intro x hxC hxG
  exact hxG.2 (self_subset_thickening hw _ (interior_subset hxC.1))

/-- The original surrounding region has only one copy in the finer
witness, provided the witness thickness is no larger than the recipe's. -/
theorem surrounding_subset_outerShell {a : ℝ} (ha : 0 < a) (hwa : w ≤ a) :
    X₀ \ (F.configuration i a).support ⊆ F.outerShell X₀ w := by
  rw [F.configuration_support_eq_thickening i ha]
  exact sdiff_subset_sdiff (Subset.refl _) (thickening_mono hwa _)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_support_eq_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.unshared_overlap_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compactSpace_doubleSource,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.doublePhysical_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.finite_doublePhysical_fiber,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.disjoint_configuration_C_copies,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.surrounding_subset_outerShell] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
