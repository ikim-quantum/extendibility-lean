import ExtendibilityPaper.Geometry.SmoothDiskSmoothedDouble
import ExtendibilityPaper.Geometry.QuarterNeighborhoodNested

/-!
# Actual smoothed readouts inside the actual doubled source

The readouts use the smoothed half-scale holes, while the doubled source
uses smoothed quarter-scale holes. Their embeddings are literal source
occurrences, their physical maps are inclusion, and the whole ambient
closed `2r` buffers fit in the corresponding native pieces when `16r ≤ a`.
These are topological source embeddings; smooth annulus classification and
completed-source witness identifications remain separate.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (X0 : Set (Ambient d)) {a : ℝ} (ha : 0 < a)

theorem smoothedUpperComplement_double_subset :
    F.smoothedUpperComplement i X0 (2*a) (by positivity) ⊆ F.smoothedUpperComplement i X0 a ha := by
  intro x hx
  exact ⟨hx.1,fun hi => hx.2 (QuarterNeighborhood.region_subset_interior_double
    (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) ha (interior_subset hi))⟩

theorem smoothedLowerComplement_double_subset :
    F.smoothedLowerComplement i X0 (2*a) (by positivity) ⊆ F.smoothedLowerComplement i X0 a ha := by
  intro x hx
  exact ⟨hx.1,fun hi => hx.2 (QuarterNeighborhood.region_subset_interior_double
    (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) ha (interior_subset hi))⟩

def smoothedLeftReadout (x : F.smoothedUpperComplement i X0 (2*a) (by positivity)) :
    F.SmoothedDoubleSource i X0 a ha :=
  DoubledCompactSource.left _ _ _ ⟨x.val,F.smoothedUpperComplement_double_subset i X0 ha x.property⟩

def smoothedRightReadout (x : F.smoothedLowerComplement i X0 (2*a) (by positivity)) :
    F.SmoothedDoubleSource i X0 a ha :=
  DoubledCompactSource.right _ _ _ ⟨x.val,F.smoothedLowerComplement_double_subset i X0 ha x.property⟩

@[simp] theorem smoothedDoublePhysical_leftReadout
    (x : F.smoothedUpperComplement i X0 (2*a) (by positivity)) :
    F.smoothedDoublePhysical i X0 a ha (F.smoothedLeftReadout i X0 ha x) = x.val := rfl

@[simp] theorem smoothedDoublePhysical_rightReadout
    (x : F.smoothedLowerComplement i X0 (2*a) (by positivity)) :
    F.smoothedDoublePhysical i X0 a ha (F.smoothedRightReadout i X0 ha x) = x.val := rfl

theorem smoothedLeftReadout_isClosedEmbedding (hX : IsCompact X0) :
    IsClosedEmbedding (F.smoothedLeftReadout i X0 ha) := by
  let : CompactSpace (F.smoothedUpperComplement i X0 (2*a) (by positivity)) :=
    isCompact_iff_compactSpace.mp (F.isCompact_smoothedUpperComplement i X0 (2*a) (by positivity) hX)
  apply ((DoubledCompactSource.continuous_left _ _ _).comp
    (continuous_subtype_val.subtype_mk _)).isClosedEmbedding
  intro x y he
  exact Subtype.ext (congrArg (F.smoothedDoublePhysical i X0 a ha) he)

theorem smoothedRightReadout_isClosedEmbedding (hX : IsCompact X0) :
    IsClosedEmbedding (F.smoothedRightReadout i X0 ha) := by
  let : CompactSpace (F.smoothedLowerComplement i X0 (2*a) (by positivity)) :=
    isCompact_iff_compactSpace.mp (F.isCompact_smoothedLowerComplement i X0 (2*a) (by positivity) hX)
  apply ((DoubledCompactSource.continuous_right _ _ _).comp
    (continuous_subtype_val.subtype_mk _)).isClosedEmbedding
  intro x y he
  exact Subtype.ext (congrArg (F.smoothedDoublePhysical i X0 a ha) he)

theorem lower_readout_subset_smoothed
    (hX : (F.configuration i a).support ⊆ X0) :
    (X0 \ (F.configuration i a).support) ∪ (F.configuration i a).B ∪
      (F.configuration i a).C ⊆ F.smoothedUpperComplement i X0 (2*a) (by positivity) := by
  have hh := F.upperComplement_subset_smoothedUpperComplement i X0 (2*a) (by positivity)
  rw [show 2*a/2 = a by ring] at hh
  exact (F.lower_readout_subset_complement i le_rfl X0 hX).trans hh

theorem upper_readout_subset_smoothed
    (hX : (F.configuration i a).support ⊆ X0) :
    (X0 \ (F.configuration i a).support) ∪ (F.configuration i a).D ∪
      (F.configuration i a).C ⊆ F.smoothedLowerComplement i X0 (2*a) (by positivity) := by
  have hh := F.lowerComplement_subset_smoothedLowerComplement i X0 (2*a) (by positivity)
  rw [show 2*a/2 = a by ring] at hh
  exact (F.upper_readout_subset_complement i le_rfl X0 hX).trans hh

theorem smoothedUpperReadout_buffer_subset (hX : IsCompact X0) {r : ℝ}
    (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    X0 ∩ cthickening (2*r) (F.smoothedUpperComplement i X0 (2*a) (by positivity)) ⊆
      F.smoothedUpperComplement i X0 a ha :=
  QuarterNeighborhood.half_exterior_buffer_subset_quarter_exterior
    (F.upperPatch_nonempty i) ha hX hr hra

theorem smoothedLowerReadout_buffer_subset (hX : IsCompact X0) {r : ℝ}
    (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    X0 ∩ cthickening (2*r) (F.smoothedLowerComplement i X0 (2*a) (by positivity)) ⊆
      F.smoothedLowerComplement i X0 a ha :=
  QuarterNeighborhood.half_exterior_buffer_subset_quarter_exterior
    (F.lowerPatch_nonempty i) ha hX hr hra

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperComplement_double_subset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerComplement_double_subset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLeftReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedRightReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lower_readout_subset_smoothed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upper_readout_subset_smoothed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadout_buffer_subset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadout_buffer_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
