import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-!
# Selected exterior witness regions on the unchanged compact completion

All original source points are retained. Exterior witness points are retained
only over boundary labels outside the fixed set, with a strict depth cutoff.
No source occurrences are identified when physical sheets intersect.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- The fixed boundary labels receive no exterior witness factors. -/
def selectedWitnessRegion (b : SmoothBoundary d M N) (a : ℝ) (K : Set N) (w : ℝ) :
    Set (Completion b a) :=
  visibleRegion b a ∪ outer b a '' {p : N × Icc (-a) 0 | p.1 ∉ K ∧ -w < p.2.val}

theorem visibleRegion_subset_selectedWitnessRegion (b : SmoothBoundary d M N)
    (a : ℝ) (K : Set N) (w : ℝ) :
    visibleRegion b a ⊆ selectedWitnessRegion b a K w := subset_union_left

@[simp] theorem original_mem_selectedWitnessRegion (b : SmoothBoundary d M N)
    (a : ℝ) (K : Set N) (w : ℝ) (x : M) :
    original b a x ∈ selectedWitnessRegion b a K w := Or.inl ⟨x,rfl⟩

theorem outer_mem_selectedWitnessRegion_iff (b : SmoothBoundary d M N)
    (a : ℝ) (K : Set N) (w : ℝ) (p : N × Icc (-a) 0) :
    outer b a p ∈ selectedWitnessRegion b a K w ↔
      p.2.val = 0 ∨ p.1 ∉ K ∧ -w < p.2.val := by
  constructor
  · rintro (hp | ⟨q,hq,he⟩)
    · exact Or.inl ((mem_visibleRegion b a _).mp hp)
    · exact Or.inr ((outer_injective b a he) ▸ hq)
  · rintro (hp | hp)
    · exact Or.inl ((mem_visibleRegion b a _).mpr hp)
    · exact Or.inr ⟨p,hp,rfl⟩

theorem selectedWitnessRegion_subset_witnessRegion (b : SmoothBoundary d M N)
    (a : ℝ) (K : Set N) {w : ℝ} (hw : 0<w) :
    selectedWitnessRegion b a K w ⊆ witnessRegion b a w := by
  rintro z (hz | ⟨p,hp,rfl⟩)
  · exact visibleRegion_subset_witnessRegion b a hw hz
  · exact hp.2

/-- With no fixed boundary, the selected witness is the ordinary strict witness. -/
@[simp] theorem selectedWitnessRegion_empty (b : SmoothBoundary d M N)
    (a : ℝ) {w : ℝ} (hw : 0<w) :
    selectedWitnessRegion b a ∅ w = witnessRegion b a w := by
  apply Set.Subset.antisymm (selectedWitnessRegion_subset_witnessRegion b a ∅ hw)
  intro z hz
  obtain ⟨z,rfl⟩ := cover_surjective b a z
  cases z with
  | inl x => exact original_mem_selectedWitnessRegion b a ∅ w x
  | inr p => exact Or.inr ⟨p,⟨Set.notMem_empty _,hz⟩,rfl⟩

/-- Fixing all boundary labels leaves exactly the original source as witness host. -/
@[simp] theorem selectedWitnessRegion_univ (b : SmoothBoundary d M N)
    (a w : ℝ) : selectedWitnessRegion b a Set.univ w = visibleRegion b a := by
  apply Set.Subset.antisymm
  · rintro z (hz | ⟨p,hp,_⟩)
    · exact hz
    · exact (hp.1 (Set.mem_univ _)).elim
  · exact visibleRegion_subset_selectedWitnessRegion b a Set.univ w

theorem selectedWitnessRegion_antitone_fixed (b : SmoothBoundary d M N)
    (a w : ℝ) {K L : Set N} (hKL : K ⊆ L) :
    selectedWitnessRegion b a L w ⊆ selectedWitnessRegion b a K w := by
  rintro z (hz | ⟨p,hp,rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨p,⟨fun hn => hp.1 (hKL hn),hp.2⟩,rfl⟩

theorem selectedWitnessRegion_mono_width (b : SmoothBoundary d M N)
    (a : ℝ) (K : Set N) {w v : ℝ} (hwv : w≤v) :
    selectedWitnessRegion b a K w ⊆ selectedWitnessRegion b a K v := by
  rintro z (hz | ⟨p,hp,rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨p,⟨hp.1,lt_of_le_of_lt (neg_le_neg hwv) hp.2⟩,rfl⟩

/-- Enlarging the bookkeeping completion changes no selected witness point
when its strict exterior cutoff fits inside the smaller width. -/
theorem inclusion_image_selectedWitnessRegion (b : SmoothBoundary d M N)
    {a c w : ℝ} (hac : a≤c) (hwa : w≤a) (K : Set N) :
    inclusion hac '' selectedWitnessRegion b a K w = selectedWitnessRegion b c K w := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with ⟨x,rfl⟩ | ⟨p,hp,rfl⟩
    · exact original_mem_selectedWitnessRegion b c K w x
    · let q : N × Icc (-c) 0 :=
        (p.1,⟨p.2.val,⟨(neg_le_neg hac).trans p.2.property.1,p.2.property.2⟩⟩)
      exact Or.inr ⟨q,hp,rfl⟩
  · rintro z (⟨x,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨original b a x,original_mem_selectedWitnessRegion b a K w x,rfl⟩
    · let q : N × Icc (-a) 0 :=
        (p.1,⟨p.2.val,⟨(neg_le_neg hwa).trans hp.2.le,p.2.property.2⟩⟩)
      exact ⟨outer b a q,Or.inr ⟨q,hp,rfl⟩,rfl⟩

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.outer_mem_selectedWitnessRegion_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_empty,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_univ,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_subset_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_image_selectedWitnessRegion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
