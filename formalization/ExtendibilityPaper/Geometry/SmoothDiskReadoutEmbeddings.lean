import ExtendibilityPaper.Geometry.SmoothDiskWitnessDomains

/-!
# Actual embedded readout pieces of the doubled disk source

Complements at a larger thickness embed into the corresponding native copy
at a smaller thickness. Their physical maps are literally inclusions. The
original BC and DC readouts are fully covered, including all of C; the C
copies are distinct, while the original surrounding region is identified.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (X₀ : Set (Ambient d)) {w b a : ℝ}

theorem upperComplement_antitone (hwb : w ≤ b) :
    F.upperComplement i X₀ b ⊆ F.upperComplement i X₀ w :=
  sdiff_subset_sdiff (Subset.refl _) (thickening_mono hwb _)

theorem lowerComplement_antitone (hwb : w ≤ b) :
    F.lowerComplement i X₀ b ⊆ F.lowerComplement i X₀ w :=
  sdiff_subset_sdiff (Subset.refl _) (thickening_mono hwb _)

/-- The full first readout piece embedded into the first native source copy. -/
def leftReadout (hwb : w ≤ b) (x : F.upperComplement i X₀ b) : F.DoubleSource i X₀ w :=
  DoubledCompactSource.left _ _ _ ⟨x.val,F.upperComplement_antitone i X₀ hwb x.property⟩

/-- The full second readout piece embedded into the second native source copy. -/
def rightReadout (hwb : w ≤ b) (x : F.lowerComplement i X₀ b) : F.DoubleSource i X₀ w :=
  DoubledCompactSource.right _ _ _ ⟨x.val,F.lowerComplement_antitone i X₀ hwb x.property⟩

@[simp] theorem doublePhysical_leftReadout (hwb : w ≤ b) (x : F.upperComplement i X₀ b) :
    F.doublePhysical i X₀ w (F.leftReadout i X₀ hwb x) = x.val := rfl

@[simp] theorem doublePhysical_rightReadout (hwb : w ≤ b) (x : F.lowerComplement i X₀ b) :
    F.doublePhysical i X₀ w (F.rightReadout i X₀ hwb x) = x.val := rfl

theorem continuous_leftReadout (hwb : w ≤ b) : Continuous (F.leftReadout i X₀ hwb) :=
  (DoubledCompactSource.continuous_left _ _ _).comp
    (continuous_subtype_val.subtype_mk _)

theorem continuous_rightReadout (hwb : w ≤ b) : Continuous (F.rightReadout i X₀ hwb) :=
  (DoubledCompactSource.continuous_right _ _ _).comp
    (continuous_subtype_val.subtype_mk _)

theorem leftReadout_injective (hwb : w ≤ b) : Function.Injective (F.leftReadout i X₀ hwb) := by
  intro x y heq
  exact Subtype.ext (congrArg (F.doublePhysical i X₀ w) heq)

theorem rightReadout_injective (hwb : w ≤ b) : Function.Injective (F.rightReadout i X₀ hwb) := by
  intro x y heq
  exact Subtype.ext (congrArg (F.doublePhysical i X₀ w) heq)

theorem leftReadout_isClosedEmbedding (hwb : w ≤ b) (hX : IsCompact X₀) :
    IsClosedEmbedding (F.leftReadout i X₀ hwb) := by
  let : CompactSpace (F.upperComplement i X₀ b) :=
    isCompact_iff_compactSpace.mp (F.isCompact_upperComplement i X₀ b hX)
  exact (F.continuous_leftReadout i X₀ hwb).isClosedEmbedding
    (F.leftReadout_injective i X₀ hwb)

theorem rightReadout_isClosedEmbedding (hwb : w ≤ b) (hX : IsCompact X₀) :
    IsClosedEmbedding (F.rightReadout i X₀ hwb) := by
  let : CompactSpace (F.lowerComplement i X₀ b) :=
    isCompact_iff_compactSpace.mp (F.isCompact_lowerComplement i X₀ b hX)
  exact (F.continuous_rightReadout i X₀ hwb).isClosedEmbedding
    (F.rightReadout_injective i X₀ hwb)

/-- Cross-readout equality is exactly equality over the shared shell. -/
theorem leftReadout_eq_rightReadout_iff (hwb : w ≤ b) (hX : IsClosed X₀)
    (hG : (F.outerShell X₀ w).Nonempty)
    (x : F.upperComplement i X₀ b) (y : F.lowerComplement i X₀ b) :
    F.leftReadout i X₀ hwb x = F.rightReadout i X₀ hwb y ↔
      x.val = y.val ∧ x.val ∈ F.outerShell X₀ w :=
  DoubledCompactSource.left_eq_right_iff (F.isClosed_outerShell X₀ w hX) hG _ _

/-- All of C is in the first readout, as opposed to merely the portion
already known to be in the native first copy. -/
theorem configuration_C_subset_upperComplement (hba : b ≤ a)
    (hX : (F.configuration i a).support ⊆ X₀) :
    (F.configuration i a).C ⊆ F.upperComplement i X₀ b := by
  intro x hx
  exact F.lower_readout_subset_complement i hba X₀ hX (Or.inr hx)

theorem configuration_C_subset_lowerComplement (hba : b ≤ a)
    (hX : (F.configuration i a).support ⊆ X₀) :
    (F.configuration i a).C ⊆ F.lowerComplement i X₀ b := by
  intro x hx
  exact F.upper_readout_subset_complement i hba X₀ hX (Or.inr hx)

/-- Every physical point of C has two distinct actual source occurrences,
each belonging to the required full readout embedding. -/
theorem exists_distinct_readout_copies_of_mem_C
    (hwb : w ≤ b) (hba : b ≤ a) (hw : 0 < w) (hXc : IsClosed X₀)
    (hG : (F.outerShell X₀ w).Nonempty)
    (hX : (F.configuration i a).support ⊆ X₀)
    {x : Ambient d} (hx : x ∈ (F.configuration i a).C) :
    ∃ u : F.upperComplement i X₀ b, ∃ v : F.lowerComplement i X₀ b,
      F.doublePhysical i X₀ w (F.leftReadout i X₀ hwb u) = x ∧
      F.doublePhysical i X₀ w (F.rightReadout i X₀ hwb v) = x ∧
      F.leftReadout i X₀ hwb u ≠ F.rightReadout i X₀ hwb v := by
  let u : F.upperComplement i X₀ b :=
    ⟨x,F.configuration_C_subset_upperComplement i X₀ hba hX hx⟩
  let v : F.lowerComplement i X₀ b :=
    ⟨x,F.configuration_C_subset_lowerComplement i X₀ hba hX hx⟩
  refine ⟨u,v,rfl,rfl,?_⟩
  intro heq
  have hxG := ((F.leftReadout_eq_rightReadout_iff i X₀ hwb hXc hG u v).mp heq).2
  exact hxG.2 (self_subset_thickening hw _ (interior_subset hx.1))

/-- Every point of the original surrounding region belongs to both
readouts, and their source occurrences are literally the same. -/
theorem exists_shared_readout_of_mem_surrounding
    (hwb : w ≤ b) (hba : b ≤ a) (ha : 0 < a) (hXc : IsClosed X₀)
    (hG : (F.outerShell X₀ w).Nonempty)
    (hX : (F.configuration i a).support ⊆ X₀)
    {x : Ambient d} (hx : x ∈ X₀ \ (F.configuration i a).support) :
    ∃ u : F.upperComplement i X₀ b, ∃ v : F.lowerComplement i X₀ b,
      u.val = x ∧ v.val = x ∧ F.leftReadout i X₀ hwb u = F.rightReadout i X₀ hwb v := by
  let u : F.upperComplement i X₀ b :=
    ⟨x,F.lower_readout_subset_complement i hba X₀ hX (Or.inl (Or.inl hx))⟩
  let v : F.lowerComplement i X₀ b :=
    ⟨x,F.upper_readout_subset_complement i hba X₀ hX (Or.inl (Or.inl hx))⟩
  refine ⟨u,v,rfl,rfl,?_⟩
  exact (F.leftReadout_eq_rightReadout_iff i X₀ hwb hXc hG u v).mpr
    ⟨rfl,F.surrounding_subset_outerShell i X₀ w ha (hwb.trans hba) hx⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.leftReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.rightReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.leftReadout_eq_rightReadout_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_subset_upperComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_subset_lowerComplement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_distinct_readout_copies_of_mem_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_shared_readout_of_mem_surrounding] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
