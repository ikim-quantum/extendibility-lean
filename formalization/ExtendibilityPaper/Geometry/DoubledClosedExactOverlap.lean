import ExtendibilityPaper.Geometry.DoubledCompactExactOverlap

/-!
# The physical union of two closed copies with exact overlap

Closedness of the two physical pieces is enough to identify their literal
double with the physical union whenever all overlaps are shared. The proof
uses the two closed source portions; no compactness, bounded window,
closedness of the gluing set, or nonempty gluing premise is required.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E : Type*} [MetricSpace E] {A B G W : Set E}

/-- The physical image of any source subset is the union of its actual
portions in the two copies. This identity does not assume injectivity. -/
theorem physical_image_eq_union_copy_preimages (S : Set (Source A B G)) :
    physical A B G '' S=
      (Subtype.val : A→E) '' ((left A B G) ⁻¹' S) ∪
        (Subtype.val : B→E) '' ((right A B G) ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases exists_copy z with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨y,hz,rfl⟩
    · exact Or.inr ⟨y,hz,rfl⟩
  · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact ⟨left A B G z,hz,rfl⟩
    · exact ⟨right A B G z,hz,rfl⟩

/-- For closed physical pieces, the physical projection is a closed map,
even if it has unshared double fibers. -/
theorem physical_isClosedMap_of_isClosed (hA : IsClosed A) (hB : IsClosed B) :
    IsClosedMap (physical A B G) := by
  intro S hS
  rw [physical_image_eq_union_copy_preimages]
  exact (hA.isClosedMap_subtype_val _ (hS.preimage (continuous_left A B G))).union
    (hB.isClosedMap_subtype_val _ (hS.preimage (continuous_right A B G)))

/-- With no unshared overlap, the entire closed source is embedded by its
physical map. No boundedness condition is imposed. -/
theorem physical_isClosedEmbedding_of_isClosed_overlap
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) :
    IsClosedEmbedding (physical A B G) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_physical A B G) (physical_injective_of_overlap_subset hG)
    (physical_isClosedMap_of_isClosed hA hB)

/-- The actual double of closed pieces is homeomorphic to their physical
union when every physical overlap belongs to the gluing set. -/
def closedUnionHomeomorph (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) :
    Source A B G ≃ₜ ↥(A∪B) :=
  (physical_isClosedEmbedding_of_isClosed_overlap hA hB hG).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_physical A B G))

@[simp] theorem closedUnionHomeomorph_apply
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) (z : Source A B G) :
    (closedUnionHomeomorph hA hB hG z).val=physical A B G z := rfl

@[simp] theorem closedUnionHomeomorph_left
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) (x : A) :
    (closedUnionHomeomorph hA hB hG (left A B G x)).val=x.val := rfl

@[simp] theorem closedUnionHomeomorph_right
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) (x : B) :
    (closedUnionHomeomorph hA hB hG (right A B G x)).val=x.val := rfl

@[simp] theorem closedUnionHomeomorph_symm_left
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) (x : A) :
    (closedUnionHomeomorph hA hB hG).symm ⟨x.val,Or.inl x.property⟩=
      left A B G x := by
  apply (closedUnionHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

@[simp] theorem closedUnionHomeomorph_symm_right
    (hA : IsClosed A) (hB : IsClosed B) (hG : A∩B⊆G) (x : B) :
    (closedUnionHomeomorph hA hB hG).symm ⟨x.val,Or.inr x.property⟩=
      right A B G x := by
  apply (closedUnionHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The closed-piece strengthening gives the same physical homeomorphism
as the compact construction whenever both apply. -/
theorem closedUnionHomeomorph_eq_unionHomeomorph
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) :
    closedUnionHomeomorph hA.isClosed hB.isClosed hG=unionHomeomorph hA hB hG := by
  ext z
  rfl

/-- Gluing two arbitrary closed pieces along their exact intersection
recovers their union, including the empty-intersection case. -/
def closedExactOverlapHomeomorph (hA : IsClosed A) (hB : IsClosed B) :
    Source A B (A∩B) ≃ₜ ↥(A∪B) :=
  closedUnionHomeomorph hA hB (Subset.refl _)

@[simp] theorem closedExactOverlapHomeomorph_apply
    (hA : IsClosed A) (hB : IsClosed B) (z : Source A B (A∩B)) :
    (closedExactOverlapHomeomorph hA hB z).val=physical A B (A∩B) z := rfl

/-- A closed window need not be compact. Local overlap control inside it
still identifies the full restricted source with the physical union. -/
def closedWindowHomeomorph (hA : IsClosed A) (hB : IsClosed B) (hW : IsClosed W)
    (hG : (A∩B)∩W⊆G) :
    Source (A∩W) (B∩W) (G∩W) ≃ₜ ↥((A∪B)∩W) :=
  (closedUnionHomeomorph (G := G∩W) (hA.inter hW) (hB.inter hW)
    (fun _ h => ⟨hG ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,h.1.2⟩)).trans
    (Homeomorph.setCongr (by ext x; simp only [mem_union,mem_inter_iff]; tauto))

@[simp] theorem closedWindowHomeomorph_apply
    (hA : IsClosed A) (hB : IsClosed B) (hW : IsClosed W) (hG : (A∩B)∩W⊆G)
    (z : Source (A∩W) (B∩W) (G∩W)) :
    (closedWindowHomeomorph hA hB hW hG z).val=
      physical (A∩W) (B∩W) (G∩W) z := rfl

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_image_eq_union_copy_preimages,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_isClosedMap_of_isClosed,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_isClosedEmbedding_of_isClosed_overlap,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_symm_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_symm_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedUnionHomeomorph_eq_unionHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedExactOverlapHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedExactOverlapHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.closedWindowHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
