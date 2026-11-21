import ExtendibilityPaper.Geometry.SmoothDiskPatchSmoothing
import ExtendibilityPaper.Geometry.SmoothDiskReadoutEmbeddings

/-!
# The actual doubled topological source of the smoothed patch complements

Each piece retains the boundary of its removed smoothed neighborhood. The
pieces are identified exactly over the part of their overlap outside the
original disk interior. Their overlap avoids the disk boundary, so the
unshared overlap is closed and the literal physical map is locally injective.
All original half-scale readouts, the two copies of C, and the shared
surrounding region are retained.

This is a compact Hausdorff topological construction. Independent smoothed
patch boundaries still require compatible smooth gluing; no smooth source,
annulus topology, or deformation is asserted here.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

omit [NeZero d] in
private theorem subset_interior_quarterNeighborhood (T : Set (Ambient d))
    (a : ℝ) (ha : 0 < a) : T ⊆ interior (QuarterNeighborhood.region T a ha) := by
  have ho : IsOpen {x : Ambient d | QuarterNeighborhood.definingFunction T a ha x < a/4} :=
    isOpen_lt (QuarterNeighborhood.contDiff_definingFunction T a ha).continuous continuous_const
  have hs : {x : Ambient d | QuarterNeighborhood.definingFunction T a ha x < a/4} ⊆
      interior (QuarterNeighborhood.region T a ha) :=
    ho.subset_interior_iff.mpr (by
      intro x hx
      change QuarterNeighborhood.definingFunction T a ha x ≤ a/4
      exact (show QuarterNeighborhood.definingFunction T a ha x < a/4 from hx).le)
  intro x hx
  apply hs
  have hb := (abs_le.mp (smoothDistance_error_le T (QuarterNeighborhood.radius a)
    (QuarterNeighborhood.radius_pos ha) x)).2
  rw [infDist_zero_of_mem hx,sub_zero] at hb
  change smoothDistance T (QuarterNeighborhood.radius a) (QuarterNeighborhood.radius_pos ha) x < a/4
  dsimp only [QuarterNeighborhood.radius] at hb ⊢
  linarith

theorem lowerPatch_subset_interior_smoothedLowerNeighborhood (a : ℝ) (ha : 0 < a) :
    F.lowerPatch i ⊆ interior (F.smoothedLowerNeighborhood i a ha) :=
  subset_interior_quarterNeighborhood (F.lowerPatch i) a ha

theorem upperPatch_subset_interior_smoothedUpperNeighborhood (a : ℝ) (ha : 0 < a) :
    F.upperPatch i ⊆ interior (F.smoothedUpperNeighborhood i a ha) :=
  subset_interior_quarterNeighborhood (F.upperPatch i) a ha

theorem smoothedLowerNeighborhood_subset_half_thickening (a : ℝ) (ha : 0 < a) :
    F.smoothedLowerNeighborhood i a ha ⊆ thickening (a/2) (F.lowerPatch i) :=
  (QuarterNeighborhood.region_trapping (F.isCompact_lowerPatch i)
    (F.lowerPatch_nonempty i) a ha).2.trans
      (cthickening_subset_thickening' (by positivity) (by linarith) _)

theorem smoothedUpperNeighborhood_subset_half_thickening (a : ℝ) (ha : 0 < a) :
    F.smoothedUpperNeighborhood i a ha ⊆ thickening (a/2) (F.upperPatch i) :=
  (QuarterNeighborhood.region_trapping (F.isCompact_upperPatch i)
    (F.upperPatch_nonempty i) a ha).2.trans
      (cthickening_subset_thickening' (by positivity) (by linarith) _)

/-- The first compact piece retains the boundary of the removed hole. -/
def smoothedUpperComplement (X₀ : Set (Ambient d)) (a : ℝ) (ha : 0 < a) : Set (Ambient d) :=
  X₀ \ interior (F.smoothedUpperNeighborhood i a ha)

/-- The second compact piece is defined with the same closed-side convention. -/
def smoothedLowerComplement (X₀ : Set (Ambient d)) (a : ℝ) (ha : 0 < a) : Set (Ambient d) :=
  X₀ \ interior (F.smoothedLowerNeighborhood i a ha)

/-- Only the overlap outside the original disk interior is shared. -/
def smoothedSharedRegion (X₀ : Set (Ambient d)) (a : ℝ) (ha : 0 < a) : Set (Ambient d) :=
  (F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) \ interior F.image

variable (X₀ : Set (Ambient d)) (a : ℝ) (ha : 0 < a)

theorem isClosed_smoothedUpperComplement (hX : IsClosed X₀) :
    IsClosed (F.smoothedUpperComplement i X₀ a ha) := hX.sdiff isOpen_interior

theorem isClosed_smoothedLowerComplement (hX : IsClosed X₀) :
    IsClosed (F.smoothedLowerComplement i X₀ a ha) := hX.sdiff isOpen_interior

theorem isCompact_smoothedUpperComplement (hX : IsCompact X₀) :
    IsCompact (F.smoothedUpperComplement i X₀ a ha) := hX.diff isOpen_interior

theorem isCompact_smoothedLowerComplement (hX : IsCompact X₀) :
    IsCompact (F.smoothedLowerComplement i X₀ a ha) := hX.diff isOpen_interior

theorem smoothedSharedRegion_subset_upper :
    F.smoothedSharedRegion i X₀ a ha ⊆ F.smoothedUpperComplement i X₀ a ha :=
  fun _ hx => hx.1.1

theorem smoothedSharedRegion_subset_lower :
    F.smoothedSharedRegion i X₀ a ha ⊆ F.smoothedLowerComplement i X₀ a ha :=
  fun _ hx => hx.1.2

theorem isClosed_smoothedSharedRegion (hX : IsClosed X₀) :
    IsClosed (F.smoothedSharedRegion i X₀ a ha) :=
  ((F.isClosed_smoothedUpperComplement i X₀ a ha hX).inter
    (F.isClosed_smoothedLowerComplement i X₀ a ha hX)).sdiff isOpen_interior

theorem isCompact_smoothedSharedRegion (hX : IsCompact X₀) :
    IsCompact (F.smoothedSharedRegion i X₀ a ha) :=
  ((F.isCompact_smoothedUpperComplement i X₀ a ha hX).inter_right
    (F.isClosed_smoothedLowerComplement i X₀ a ha hX.isClosed)).diff isOpen_interior

/-- Every original boundary point lies strictly inside at least one
removed smoothed neighborhood, so it cannot belong to the physical overlap. -/
theorem smoothed_overlap_disjoint_frontier :
    Disjoint (F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha)
      (frontier F.image) := by
  apply disjoint_left.mpr
  intro x hx hxf
  rw [← F.boundaryMap_range_eq_frontier,← F.lowerPatch_union_upperPatch i] at hxf
  rcases hxf with hxl | hxu
  · exact hx.2.2 (F.lowerPatch_subset_interior_smoothedLowerNeighborhood i a ha hxl)
  · exact hx.1.2 (F.upperPatch_subset_interior_smoothedUpperNeighborhood i a ha hxu)

/-- Removing the shared part leaves exactly the closed overlap inside
the physical disk; the missing disk boundary is justified by separation. -/
theorem smoothed_unshared_overlap_eq :
    (F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) \
        F.smoothedSharedRegion i X₀ a ha =
      (F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) ∩ F.image := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,interior_subset ?_⟩
    by_contra hi
    exact hn ⟨hx,hi⟩
  · rintro ⟨hx,hxK⟩
    refine ⟨hx,fun hG => ?_⟩
    apply disjoint_left.mp (F.smoothed_overlap_disjoint_frontier i X₀ a ha) hx
    rw [frontier,F.isClosed_image.closure_eq]
    exact ⟨hxK,hG.2⟩

theorem isClosed_smoothed_unshared_overlap (hX : IsClosed X₀) :
    IsClosed ((F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) \
      F.smoothedSharedRegion i X₀ a ha) := by
  rw [F.smoothed_unshared_overlap_eq]
  exact ((F.isClosed_smoothedUpperComplement i X₀ a ha hX).inter
    (F.isClosed_smoothedLowerComplement i X₀ a ha hX)).inter F.isClosed_image

/-- The literal compact doubled topological source; smooth gluing remains separate. -/
abbrev SmoothedDoubleSource := DoubledCompactSource.Source
  (F.smoothedUpperComplement i X₀ a ha) (F.smoothedLowerComplement i X₀ a ha)
  (F.smoothedSharedRegion i X₀ a ha)

def smoothedDoublePhysical : F.SmoothedDoubleSource i X₀ a ha → Ambient d :=
  DoubledCompactSource.physical _ _ _

theorem compactSpace_smoothedDoubleSource (hX : IsCompact X₀) :
    CompactSpace (F.SmoothedDoubleSource i X₀ a ha) :=
  DoubledCompactSource.compactSpace_source (F.isCompact_smoothedUpperComplement i X₀ a ha hX)
    (F.isCompact_smoothedLowerComplement i X₀ a ha hX)

theorem smoothedDoublePhysical_isLocallyInjective (hX : IsClosed X₀)
    (hG : (F.smoothedSharedRegion i X₀ a ha).Nonempty) :
    IsLocallyInjective (F.smoothedDoublePhysical i X₀ a ha) :=
  DoubledCompactSource.physical_isLocallyInjective_of_isClosed_difference
    (F.isClosed_smoothedSharedRegion i X₀ a ha hX) hG
    (F.smoothedSharedRegion_subset_upper i X₀ a ha) (F.smoothedSharedRegion_subset_lower i X₀ a ha)
    (F.isClosed_smoothed_unshared_overlap i X₀ a ha hX)

theorem finite_smoothedDoublePhysical_fiber (x : Ambient d) :
    Finite {z : F.SmoothedDoubleSource i X₀ a ha // F.smoothedDoublePhysical i X₀ a ha z = x} :=
  DoubledCompactSource.finite_physical_fiber x

/-- The whole original half-scale first readout lies in the actual new piece. -/
theorem upperComplement_subset_smoothedUpperComplement :
    F.upperComplement i X₀ (a/2) ⊆ F.smoothedUpperComplement i X₀ a ha := by
  intro x hx
  exact ⟨hx.1,fun hi => hx.2
    (F.smoothedUpperNeighborhood_subset_half_thickening i a ha (interior_subset hi))⟩

theorem lowerComplement_subset_smoothedLowerComplement :
    F.lowerComplement i X₀ (a/2) ⊆ F.smoothedLowerComplement i X₀ a ha := by
  intro x hx
  exact ⟨hx.1,fun hi => hx.2
    (F.smoothedLowerNeighborhood_subset_half_thickening i a ha (interior_subset hi))⟩

/-- All of the original C region is in both pieces whenever the original
configuration lies in the chosen outer region. -/
theorem configuration_C_subset_smoothed_overlap
    (hX : (F.configuration i a).support ⊆ X₀) :
    (F.configuration i a).C ⊆
      F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha := by
  intro x hx
  exact ⟨F.upperComplement_subset_smoothedUpperComplement i X₀ a ha
      (F.configuration_C_subset_upperComplement i X₀ (by linarith : a/2 ≤ a) hX hx),
    F.lowerComplement_subset_smoothedLowerComplement i X₀ a ha
      (F.configuration_C_subset_lowerComplement i X₀ (by linarith : a/2 ≤ a) hX hx)⟩

theorem configuration_C_disjoint_smoothedSharedRegion :
    Disjoint (F.configuration i a).C (F.smoothedSharedRegion i X₀ a ha) := by
  apply disjoint_left.mpr
  intro x hx hG
  exact hG.2 hx.1

/-- The original surrounding region is still literally shared. The
trapping bound, rather than equality with an unsmoothed hole, gives this. -/
theorem surrounding_subset_smoothedSharedRegion :
    X₀ \ (F.configuration i a).support ⊆ F.smoothedSharedRegion i X₀ a ha := by
  intro x hx
  have hav : x ∉ thickening a F.image := by
    rw [F.configuration_support_eq_thickening i ha] at hx
    exact hx.2
  have upperS : F.smoothedUpperNeighborhood i a ha ⊆ thickening a F.image :=
    (F.smoothedUpperNeighborhood_subset_half_thickening i a ha).trans
      ((thickening_mono (by linarith : a/2 ≤ a) _).trans
        (thickening_subset_of_subset a (F.upperPatch_subset_image i)))
  have lowerS : F.smoothedLowerNeighborhood i a ha ⊆ thickening a F.image :=
    (F.smoothedLowerNeighborhood_subset_half_thickening i a ha).trans
      ((thickening_mono (by linarith : a/2 ≤ a) _).trans
        (thickening_subset_of_subset a (F.lowerPatch_subset_image i)))
  exact ⟨⟨⟨hx.1,fun hi => hav (upperS (interior_subset hi))⟩,
    ⟨hx.1,fun hi => hav (lowerS (interior_subset hi))⟩⟩,
    fun hi => hav (self_subset_thickening ha _ (interior_subset hi))⟩

/-- Each original C point has two distinct actual source occurrences,
with the same physical location. -/
theorem exists_distinct_smoothed_copies_of_mem_C (hXc : IsClosed X₀)
    (hG : (F.smoothedSharedRegion i X₀ a ha).Nonempty)
    (hX : (F.configuration i a).support ⊆ X₀)
    {x : Ambient d} (hx : x ∈ (F.configuration i a).C) :
    ∃ u v : F.SmoothedDoubleSource i X₀ a ha,
      F.smoothedDoublePhysical i X₀ a ha u = x ∧
      F.smoothedDoublePhysical i X₀ a ha v = x ∧ u ≠ v := by
  have hm := F.configuration_C_subset_smoothed_overlap i X₀ a ha hX hx
  refine ⟨DoubledCompactSource.left _ _ _ ⟨x,hm.1⟩,
    DoubledCompactSource.right _ _ _ ⟨x,hm.2⟩,rfl,rfl,?_⟩
  apply DoubledCompactSource.left_ne_right_of_notMem
    (F.isClosed_smoothedSharedRegion i X₀ a ha hXc) hG
  exact fun hmem => disjoint_left.mp (F.configuration_C_disjoint_smoothedSharedRegion i X₀ a ha) hx hmem

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_subset_interior_smoothedLowerNeighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_subset_interior_smoothedUpperNeighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerNeighborhood_subset_half_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperNeighborhood_subset_half_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedUpperComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedLowerComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothed_overlap_disjoint_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothed_unshared_overlap_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosed_smoothed_unshared_overlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compactSpace_smoothedDoubleSource,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedDoublePhysical_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.finite_smoothedDoublePhysical_fiber,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_subset_smoothedUpperComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerComplement_subset_smoothedLowerComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_subset_smoothed_overlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_disjoint_smoothedSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.surrounding_subset_smoothedSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_distinct_smoothed_copies_of_mem_C] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
