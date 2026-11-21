import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# Two compact source copies sharing exactly a closed region

The source is a literal subset of `E × ℝ`: the two copies sit at the positive
and negative distances from the shared region. Their physical map forgets
this extra coordinate. It identifies the shared region and retains distinct
source points over the rest of the overlap. This constructs a compact
Hausdorff source; no smooth manifold or annulus assertion is made here.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource

variable {E : Type*} [MetricSpace E]

def upper (G : Set E) (x : E) : E × ℝ := (x,infDist x G)
def lower (G : Set E) (x : E) : E × ℝ := (x,-infDist x G)

def carrier (A B G : Set E) : Set (E × ℝ) := upper G '' A ∪ lower G '' B

abbrev Source (A B G : Set E) := ↥(carrier A B G)

theorem continuous_upper (G : Set E) : Continuous (upper G) :=
  continuous_id.prodMk (continuous_infDist_pt G)

theorem continuous_lower (G : Set E) : Continuous (lower G) :=
  continuous_id.prodMk (continuous_infDist_pt G).neg

theorem isCompact_carrier {A B G : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (carrier A B G) :=
  (hA.image (continuous_upper G)).union (hB.image (continuous_lower G))

/-- Install this compactness instance when using the constructed source. -/
theorem compactSpace_source {A B G : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    CompactSpace (Source A B G) :=
  isCompact_iff_compactSpace.mp (isCompact_carrier (G := G) hA hB)

theorem t2Space_source (A B G : Set E) : T2Space (Source A B G) := inferInstance

def left (A B G : Set E) (x : A) : Source A B G :=
  ⟨upper G x.val,Or.inl ⟨x.val,x.property,rfl⟩⟩

def right (A B G : Set E) (x : B) : Source A B G :=
  ⟨lower G x.val,Or.inr ⟨x.val,x.property,rfl⟩⟩

/-- The actual physical map preserves the original ambient point. -/
def physical (A B G : Set E) (x : Source A B G) : E := x.val.1

@[simp] theorem physical_left (A B G : Set E) (x : A) :
    physical A B G (left A B G x) = x.val := rfl

@[simp] theorem physical_right (A B G : Set E) (x : B) :
    physical A B G (right A B G x) = x.val := rfl

theorem continuous_physical (A B G : Set E) : Continuous (physical A B G) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_left (A B G : Set E) : Continuous (left A B G) :=
  ((continuous_upper G).comp continuous_subtype_val).subtype_mk _

theorem continuous_right (A B G : Set E) : Continuous (right A B G) :=
  ((continuous_lower G).comp continuous_subtype_val).subtype_mk _

theorem left_injective (A B G : Set E) : Function.Injective (left A B G) := by
  intro x y h
  exact Subtype.ext (congrArg (physical A B G) h)

theorem right_injective (A B G : Set E) : Function.Injective (right A B G) := by
  intro x y h
  exact Subtype.ext (congrArg (physical A B G) h)

theorem left_isClosedEmbedding {A B G : Set E} (hA : IsCompact A) :
    IsClosedEmbedding (left A B G) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  exact (continuous_left A B G).isClosedEmbedding (left_injective A B G)

theorem right_isClosedEmbedding {A B G : Set E} (hB : IsCompact B) :
    IsClosedEmbedding (right A B G) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact (continuous_right A B G).isClosedEmbedding (right_injective A B G)

/-- The only identification across copies occurs at the same point of the
closed shared region. Nonemptiness excludes `infDist`'s empty-set default. -/
theorem left_eq_right_iff {A B G : Set E} (hG : IsClosed G) (hne : G.Nonempty)
    (x : A) (y : B) :
    left A B G x = right A B G y ↔ x.val = y.val ∧ x.val ∈ G := by
  constructor
  · intro h
    have hxy : x.val = y.val := congrArg (physical A B G) h
    have hh := congrArg (fun z : Source A B G => z.val.2) h
    change infDist x.val G = -infDist y.val G at hh
    rw [← hxy] at hh
    exact ⟨hxy,(hG.mem_iff_infDist_zero hne).mpr (by linarith)⟩
  · rintro ⟨hxy,hxG⟩
    apply Subtype.ext
    simp only [left,right,upper,lower]
    rw [← hxy,infDist_zero_of_mem hxG,neg_zero]

/-- The physical image is exactly the union of the two original pieces. -/
theorem range_physical (A B G : Set E) : range (physical A B G) = A ∪ B := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rcases z.property with ⟨y,hy,he⟩ | ⟨y,hy,he⟩
    · exact Or.inl (by simpa only [physical,← he,upper] using hy)
    · exact Or.inr (by simpa only [physical,← he,lower] using hy)
  · rintro (hx | hx)
    · exact ⟨left A B G ⟨x,hx⟩,rfl⟩
    · exact ⟨right A B G ⟨x,hx⟩,rfl⟩

/-- Every source point belongs to one of the two retained copies. -/
theorem range_left_union_range_right (A B G : Set E) :
    range (left A B G) ∪ range (right A B G) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases z.property with ⟨x,hx,hxz⟩ | ⟨x,hx,hxz⟩
  · exact Or.inl ⟨⟨x,hx⟩,Subtype.ext hxz⟩
  · exact Or.inr ⟨⟨x,hx⟩,Subtype.ext hxz⟩

/-- The shared region has a single literal zero-height copy in the source. -/
def shared (A B G : Set E) (hGA : G ⊆ A) (x : G) : Source A B G :=
  left A B G ⟨x.val,hGA x.property⟩

@[simp] theorem shared_val (A B G : Set E) (hGA : G ⊆ A) (x : G) :
    (shared A B G hGA x).val = (x.val,0) := by
  simp [shared,left,upper,infDist_zero_of_mem x.property]

theorem shared_eq_right (A B G : Set E) (hGA : G ⊆ A) (hGB : G ⊆ B) (x : G) :
    shared A B G hGA x = right A B G ⟨x.val,hGB x.property⟩ := by
  apply Subtype.ext
  simp [shared,left,right,upper,lower,infDist_zero_of_mem x.property]

/-- The source intersection is exactly the single copy of the shared
region, even if the original physical pieces overlap elsewhere. -/
theorem range_left_inter_range_right {A B G : Set E}
    (hG : IsClosed G) (hne : G.Nonempty) (hGA : G ⊆ A) (hGB : G ⊆ B) :
    range (left A B G) ∩ range (right A B G) = range (shared A B G hGA) := by
  apply Subset.antisymm
  · rintro z ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
    have hxG := ((left_eq_right_iff hG hne x y).mp hy.symm).2
    exact ⟨⟨x.val,hxG⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨⟨x.val,hGA x.property⟩,rfl⟩,
      ⟨⟨x.val,hGB x.property⟩,(shared_eq_right A B G hGA hGB x).symm⟩⟩

/-- Any region outside the shared part has disjoint copies as source
regions. No physical separation of their images is assumed. -/
theorem disjoint_copies_of_disjoint {A B G C : Set E}
    (hG : IsClosed G) (hne : G.Nonempty) (hCG : Disjoint C G) :
    Disjoint (left A B G '' (Subtype.val ⁻¹' C))
      (right A B G '' (Subtype.val ⁻¹' C)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxG := ((left_eq_right_iff hG hne x y).mp he.symm).2
  exact Set.disjoint_left.mp hCG hx hxG

/-- In particular, the two source points over a point of the physical
overlap outside `G` remain distinct. -/
theorem left_ne_right_of_notMem {A B G : Set E}
    (hG : IsClosed G) (hne : G.Nonempty) {x : E} (hxA : x ∈ A) (hxB : x ∈ B)
    (hxG : x ∉ G) : left A B G ⟨x,hxA⟩ ≠ right A B G ⟨x,hxB⟩ := by
  intro h
  exact hxG ((left_eq_right_iff hG hne _ _).mp h).2

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.isCompact_carrier,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.compactSpace_source,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.left_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.right_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.left_eq_right_iff,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_physical,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_left_union_range_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_left_inter_range_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.disjoint_copies_of_disjoint,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.left_ne_right_of_notMem] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
