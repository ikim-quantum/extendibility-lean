import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The actual compact source obtained by attaching an exterior collar

The source is realized in `M × ℝ` as the union of `M × {0}` and
`boundary(M) × [-a,0]`. Only the two copies of the seam are identified;
distinct source points with the same physical image remain distinct.
Compactness and continuity of the extended physical map are proved from
the source geometry. No global embedding of the physical immersion is used.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace SmoothBoundary

/-- The actual boundary parametrization has closed image. -/
theorem isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M] (b : SmoothBoundary d M N) :
    IsClosedEmbedding b.inclusion := by
  refine ⟨b.embedding, ?_⟩
  rw [b.range_eq]
  exact (𝓡∂ d).isClosed_boundary (n := ∞) (by simp)

/-- Boundary compactness is a consequence of the compact source, rather
than an additional assumption on its parametrization. -/
theorem compactSpace [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (b : SmoothBoundary d M N) : CompactSpace N :=
  b.isClosedEmbedding.compactSpace

end SmoothBoundary

namespace WorkingCollar

/-- A concrete model of `M` with `N × [-a,0]` attached along its zero end. -/
def Completion (b : SmoothBoundary d M N) (a : ℝ) :=
  {z : M × ℝ // z.2 = 0 ∨ z.1 ∈ range b.inclusion ∧ z.2 ∈ Icc (-a) 0}

instance (b : SmoothBoundary d M N) (a : ℝ) : TopologicalSpace (Completion b a) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance [T2Space M] (b : SmoothBoundary d M N) (a : ℝ) : T2Space (Completion b a) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The original source remains a literal embedded copy in the completion. -/
def original (b : SmoothBoundary d M N) (a : ℝ) (x : M) : Completion b a :=
  ⟨(x, 0), Or.inl rfl⟩

/-- The added strip is indexed by boundary source points, not physical positions. -/
def outer (b : SmoothBoundary d M N) (a : ℝ) (p : N × Icc (-a) 0) : Completion b a :=
  ⟨(b.inclusion p.1, p.2.val), Or.inr ⟨⟨p.1, rfl⟩, p.2.property⟩⟩

@[simp] theorem original_val (b : SmoothBoundary d M N) (a : ℝ) (x : M) :
    (original b a x).val = (x, 0) := rfl

@[simp] theorem outer_val (b : SmoothBoundary d M N) (a : ℝ) (p : N × Icc (-a) 0) :
    (outer b a p).val = (b.inclusion p.1, p.2.val) := rfl

theorem original_injective (b : SmoothBoundary d M N) (a : ℝ) :
    Function.Injective (original b a) := by
  intro x y h
  exact congrArg (fun z : Completion b a => z.val.1) h

theorem outer_injective (b : SmoothBoundary d M N) (a : ℝ) :
    Function.Injective (outer b a) := by
  intro p q h
  apply Prod.ext
  · exact b.embedding.injective (congrArg (fun z : Completion b a => z.val.1) h)
  · exact Subtype.ext (congrArg (fun z : Completion b a => z.val.2) h)

/-- The only identifications between the two pieces occur at the original seam. -/
theorem original_eq_outer_iff (b : SmoothBoundary d M N) (a : ℝ)
    (x : M) (p : N × Icc (-a) 0) :
    original b a x = outer b a p ↔ x = b.inclusion p.1 ∧ p.2.val = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Completion b a => z.val.1) h,
      (congrArg (fun z : Completion b a => z.val.2) h).symm⟩
  · rintro ⟨hx, ht⟩
    apply Subtype.ext
    exact Prod.ext hx ht.symm

@[simp] theorem outer_zero (b : SmoothBoundary d M N) (a : ℝ) (ha : 0 ≤ a) (n : N) :
    outer b a (n, ⟨0, neg_nonpos.mpr ha, le_rfl⟩) =
      original b a (b.inclusion n) := rfl

theorem continuous_original (b : SmoothBoundary d M N) (a : ℝ) :
    Continuous (original b a) := by
  exact (continuous_id.prodMk continuous_const).subtype_mk _

theorem continuous_outer (b : SmoothBoundary d M N) (a : ℝ) :
    Continuous (outer b a) := by
  exact ((b.inclusion.contMDiff.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The two closed pieces cover the actual completion. -/
def cover (b : SmoothBoundary d M N) (a : ℝ) :
    M ⊕ (N × Icc (-a) 0) → Completion b a :=
  Sum.elim (original b a) (outer b a)

theorem cover_surjective (b : SmoothBoundary d M N) (a : ℝ) :
    Function.Surjective (cover b a) := by
  intro z
  rcases z.property with ht | ⟨⟨n, hn⟩, ht⟩
  · exact ⟨Sum.inl z.val.1, Subtype.ext (Prod.ext rfl ht.symm)⟩
  · exact ⟨Sum.inr (n, ⟨z.val.2, ht⟩), Subtype.ext (Prod.ext hn rfl)⟩

theorem continuous_cover (b : SmoothBoundary d M N) (a : ℝ) :
    Continuous (cover b a) :=
  (continuous_original b a).sumElim (continuous_outer b a)

instance [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (b : SmoothBoundary d M N) (a : ℝ) : CompactSpace (Completion b a) := by
  let : CompactSpace N := b.compactSpace
  exact (cover_surjective b a).compactSpace (continuous_cover b a)

theorem original_isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (b : SmoothBoundary d M N) (a : ℝ) :
    IsClosedEmbedding (original b a) :=
  (continuous_original b a).isClosedEmbedding (original_injective b a)

theorem outer_isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (b : SmoothBoundary d M N) (a : ℝ) :
    IsClosedEmbedding (outer b a) := by
  let : CompactSpace N := b.compactSpace
  exact (continuous_outer b a).isClosedEmbedding (outer_injective b a)

theorem cover_isQuotientMap [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (b : SmoothBoundary d M N) (a : ℝ) :
    IsQuotientMap (cover b a) := by
  let : CompactSpace N := b.compactSpace
  exact .of_surjective_continuous (cover_surjective b a) (continuous_cover b a)

/-- The subspace topology is exactly the attachment topology: a map out is
continuous precisely when its restrictions to the two pieces are continuous. -/
theorem continuous_iff_on_pieces [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (b : SmoothBoundary d M N) (a : ℝ)
    {Z : Type*} [TopologicalSpace Z] (g : Completion b a → Z) :
    Continuous g ↔ Continuous (g ∘ original b a) ∧ Continuous (g ∘ outer b a) := by
  rw [(cover_isQuotientMap b a).continuous_iff, continuous_sum_dom]
  rfl

/-- Extend the original immersion along actual boundary normals. Negative
signed collar parameters point outwards, matching the inward-collar convention. -/
def extendedMap (f : ImmersedRegion d M N) (normal : f.UnitNormal) (a : ℝ)
    (z : Completion f.boundary a) : Ambient d :=
  if ht : z.val.2 = 0 then f.map z.val.1
  else f.map z.val.1 - z.val.2 • normal.map (Classical.choose (z.property.resolve_left ht).1)

@[simp] theorem extendedMap_original (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (a : ℝ) (x : M) :
    extendedMap f normal a (original f.boundary a x) = f.map x := by
  simp [extendedMap, original]

@[simp] theorem extendedMap_outer (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (a : ℝ) (p : N × Icc (-a) 0) :
    extendedMap f normal a (outer f.boundary a p) =
      f.boundaryMap p.1 - p.2.val • normal.map p.1 := by
  unfold extendedMap
  split_ifs with ht
  · change p.2.val = 0 at ht
    simp only [ht, zero_smul, sub_zero]
    rfl
  · have hn : Classical.choose ((outer f.boundary a p).property.resolve_left ht).1 = p.1 :=
      f.boundary.embedding.injective
        (Classical.choose_spec ((outer f.boundary a p).property.resolve_left ht).1)
    rw [hn]
    rfl

/-- Continuity is descended from the two compact pieces, whose physical
maps agree exactly at the seam. -/
theorem continuous_extendedMap [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (a : ℝ) :
    Continuous (extendedMap f normal a) := by
  apply (cover_isQuotientMap f.boundary a).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · simpa only [Function.comp_def, cover, Sum.elim_inl, extendedMap_original] using
      f.map.contMDiff.continuous
  · simp only [Function.comp_def, cover, Sum.elim_inr, extendedMap_outer]
    apply Continuous.sub
    · exact f.boundaryMap.contMDiff.continuous.comp continuous_fst
    · apply Continuous.smul (M := ℝ)
        (f := fun p : N × Icc (-a) 0 => (p.2 : ℝ))
        (g := fun p : N × Icc (-a) 0 => normal.map p.1)
      · exact continuous_subtype_val.comp continuous_snd
      · exact normal.map.contMDiff.continuous.comp continuous_fst

end WorkingCollar
end ExtendibilityPaper.Geometry
