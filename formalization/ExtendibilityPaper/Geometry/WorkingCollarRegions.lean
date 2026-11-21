import ExtendibilityPaper.Geometry.WorkingCollarRestriction

/-!
# Visible and witness regions inside the compact working collar

The original source is closed. The outer witness uses a strict signed-depth
inequality, as in the manuscript's open exterior collar. Spins exactly on the
outer cutoff are therefore excluded from that witness.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

def visibleRegion (b : SmoothBoundary d M N) (a : ℝ) : Set (Completion b a) :=
  range (original b a)

def witnessRegion (b : SmoothBoundary d M N) (a w : ℝ) : Set (Completion b a) :=
  {z | -w < z.val.2}

@[simp] theorem mem_visibleRegion (b : SmoothBoundary d M N) (a : ℝ)
    (z : Completion b a) : z ∈ visibleRegion b a ↔ z.val.2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨z.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩

@[simp] theorem mem_witnessRegion (b : SmoothBoundary d M N) (a w : ℝ)
    (z : Completion b a) : z ∈ witnessRegion b a w ↔ -w < z.val.2 := Iff.rfl

theorem visibleRegion_isClosed (b : SmoothBoundary d M N) (a : ℝ) :
    IsClosed (visibleRegion b a) := by
  have h : visibleRegion b a = {z : Completion b a | z.val.2 = 0} := by
    ext z
    exact mem_visibleRegion b a z
  rw [h]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

theorem witnessRegion_isOpen (b : SmoothBoundary d M N) (a w : ℝ) :
    IsOpen (witnessRegion b a w) :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

theorem visibleRegion_subset_witnessRegion (b : SmoothBoundary d M N) (a : ℝ)
    {w : ℝ} (hw : 0 < w) : visibleRegion b a ⊆ witnessRegion b a w := by
  intro z hz
  change -w < z.val.2
  rw [(mem_visibleRegion b a z).mp hz]
  exact neg_neg_of_pos hw

theorem witnessRegion_mono (b : SmoothBoundary d M N) (a : ℝ)
    {w v : ℝ} (hwv : w ≤ v) : witnessRegion b a w ⊆ witnessRegion b a v := by
  intro z hz
  exact lt_of_le_of_lt (neg_le_neg hwv) hz

theorem inclusion_preimage_visibleRegion (b : SmoothBoundary d M N)
    {a c : ℝ} (hac : a ≤ c) :
    inclusion hac ⁻¹' visibleRegion b c = visibleRegion b a := by
  ext z
  simp only [mem_preimage, mem_visibleRegion, inclusion_val]

theorem inclusion_preimage_witnessRegion (b : SmoothBoundary d M N)
    {a c : ℝ} (hac : a ≤ c) (w : ℝ) :
    inclusion hac ⁻¹' witnessRegion b c w = witnessRegion b a w := rfl

theorem inclusion_image_visibleRegion (b : SmoothBoundary d M N)
    {a c : ℝ} (hac : a ≤ c) :
    inclusion hac '' visibleRegion b a = visibleRegion b c := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨original b a x, ⟨x, rfl⟩, rfl⟩

/-- Enlarging the compact working collar leaves the actual open witness
unchanged whenever its cutoff fits in the smaller working collar. -/
theorem inclusion_image_witnessRegion (b : SmoothBoundary d M N)
    {a c w : ℝ} (hac : a ≤ c) (hwa : w ≤ a) :
    inclusion hac '' witnessRegion b a w = witnessRegion b c w := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    have hp : z.val.2 = 0 ∨ z.val.1 ∈ range b.inclusion ∧ z.val.2 ∈ Icc (-a) 0 := by
      rcases z.property with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, ⟨(neg_le_neg hwa).trans hz.le, h.2.2⟩⟩
    exact ⟨⟨z.val, hp⟩, hz, rfl⟩

end ExtendibilityPaper.Geometry.WorkingCollar
