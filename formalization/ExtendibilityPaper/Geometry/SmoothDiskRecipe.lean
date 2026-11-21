import ExtendibilityPaper.Geometry.SmoothDiskEmbedding
import ExtendibilityPaper.Geometry.RoundBallHemispheres
import ExtendibilityPaper.Geometry.MicroRecipe

/-!
# The geometric recipe of an arbitrary smooth embedded disk

The two patches are the images of the actual closed coordinate hemispheres.
The four regions use their open metric neighborhoods and the interior of
the physical disk. The topological identification of that interior with the
manuscript's linking-number locus is a separate result; no such identification
is assumed here.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open MicroRecipe RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

def lowerPatch : Set (Ambient d) := F.boundaryMap '' lowerHemisphere i
def upperPatch : Set (Ambient d) := F.boundaryMap '' upperHemisphere i
def equator : Set (Ambient d) := F.boundaryMap '' coordinateEquator i

theorem isCompact_lowerPatch : IsCompact (F.lowerPatch i) :=
  (isCompact_lowerHemisphere i).image F.boundaryMap.contMDiff.continuous

theorem isCompact_upperPatch : IsCompact (F.upperPatch i) :=
  (isCompact_upperHemisphere i).image F.boundaryMap.contMDiff.continuous

theorem isCompact_equator : IsCompact (F.equator i) :=
  (isCompact_coordinateEquator i).image F.boundaryMap.contMDiff.continuous

theorem lowerPatch_union_upperPatch : F.lowerPatch i ∪ F.upperPatch i = range F.boundaryMap := by
  rw [lowerPatch, upperPatch, ← image_union, lowerHemisphere_union_upperHemisphere, image_univ]

theorem lowerPatch_inter_upperPatch : F.lowerPatch i ∩ F.upperPatch i = F.equator i := by
  rw [lowerPatch, upperPatch, ← image_inter F.boundaryMap_injective,
    lowerHemisphere_inter_upperHemisphere, equator]

theorem equator_subset_lowerPatch : F.equator i ⊆ F.lowerPatch i :=
  image_mono (coordinateEquator_subset_lowerHemisphere i)

theorem equator_subset_upperPatch : F.equator i ⊆ F.upperPatch i :=
  image_mono (coordinateEquator_subset_upperHemisphere i)

theorem lowerPatch_subset_image : F.lowerPatch i ⊆ F.image :=
  (image_subset_range _ _).trans F.boundary_subset_image

theorem upperPatch_subset_image : F.upperPatch i ⊆ F.image :=
  (image_subset_range _ _).trans F.boundary_subset_image

/-- The literal four disjoint regions associated with the embedded disk. -/
def configuration (a : ℝ) : Configuration (Ambient d) := by
  let L := thickening a (F.lowerPatch i)
  let U := thickening a (F.upperPatch i)
  refine ⟨L \ U, interior F.image \ (L ∪ U), U \ L, L ∩ U,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply disjoint_left.mpr <;> intro x hx hy <;> simp_all

@[simp] theorem configuration_input (a : ℝ) :
    (F.configuration i a).input = thickening a (F.lowerPatch i) := by
  ext x
  simp only [Configuration.input, configuration, mem_union, mem_sdiff, mem_inter_iff]
  tauto

@[simp] theorem configuration_discardedSide (a : ℝ) :
    (F.configuration i a).discardedSide = thickening a (F.upperPatch i) := by
  ext x
  simp only [Configuration.discardedSide, configuration, mem_union, mem_sdiff, mem_inter_iff]
  tauto

theorem configuration_support (a : ℝ) :
    (F.configuration i a).support = interior F.image ∪ thickening a (range F.boundaryMap) := by
  rw [← F.lowerPatch_union_upperPatch i, thickening_union]
  ext x
  simp only [Configuration.support, configuration, mem_union, mem_sdiff, mem_inter_iff]
  tauto

theorem configuration_C (a : ℝ) :
    (F.configuration i a).C = interior F.image \ thickening a (range F.boundaryMap) := by
  rw [← F.lowerPatch_union_upperPatch i, thickening_union]
  rfl

/-- Increasing thickness weakens the configuration in the exact four-set
order used by the quantum monotonicity theorem. -/
theorem configuration_stronger {a b : ℝ} (hab : a ≤ b) :
    Configuration.Stronger (F.configuration i a) (F.configuration i b) := by
  constructor
  · rw [configuration_input, configuration_input]
    exact thickening_mono hab _
  · rw [configuration_discardedSide, configuration_discardedSide]
    exact thickening_mono hab _
  · rw [configuration_C, configuration_C]
    exact sdiff_subset_sdiff (Subset.refl _) (thickening_mono hab _)
  · rw [configuration_support, configuration_support]
    exact union_subset_union (Subset.refl _) (thickening_mono hab _)

/-- The lower annular readout avoids the upper patch's smaller neighborhood.
The surrounding region is defined literally as the part of `X₀` outside the
configuration support. -/
theorem lower_readout_subset_complement {a b : ℝ} (hab : b ≤ a)
    (X₀ : Set (Ambient d)) (hX : (F.configuration i a).support ⊆ X₀) :
    (X₀ \ (F.configuration i a).support) ∪ (F.configuration i a).B ∪
      (F.configuration i a).C ⊆ X₀ \ thickening b (F.upperPatch i) := by
  have hba := thickening_mono hab (F.upperPatch i)
  intro x hx
  refine ⟨?_, ?_⟩
  · rcases hx with (hx | hx) | hx
    · exact hx.1
    · exact hX (Or.inl (Or.inl (Or.inl hx)))
    · exact hX (Or.inl (Or.inl (Or.inr hx)))
  · intro hb
    have ha := hba hb
    rcases hx with (hx | hx) | hx
    · apply hx.2
      have hs : x ∈ (F.configuration i a).discardedSide := by
        rwa [configuration_discardedSide]
      rcases hs with hs | hs
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
    · exact hx.2 ha
    · exact hx.2 (Or.inr ha)

/-- The upper annular readout avoids the lower patch's smaller neighborhood. -/
theorem upper_readout_subset_complement {a b : ℝ} (hab : b ≤ a)
    (X₀ : Set (Ambient d)) (hX : (F.configuration i a).support ⊆ X₀) :
    (X₀ \ (F.configuration i a).support) ∪ (F.configuration i a).D ∪
      (F.configuration i a).C ⊆ X₀ \ thickening b (F.lowerPatch i) := by
  have hba := thickening_mono hab (F.lowerPatch i)
  intro x hx
  refine ⟨?_, ?_⟩
  · rcases hx with (hx | hx) | hx
    · exact hx.1
    · exact hX (Or.inl (Or.inr hx))
    · exact hX (Or.inl (Or.inl (Or.inr hx)))
  · intro hb
    have ha := hba hb
    rcases hx with (hx | hx) | hx
    · apply hx.2
      have hs : x ∈ (F.configuration i a).input := by
        rwa [configuration_input]
      rcases hs with hs | hs
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inr hs
    · exact hx.2 ha
    · exact hx.2 (Or.inl ha)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_inter_upperPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_support,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_stronger,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lower_readout_subset_complement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upper_readout_subset_complement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
