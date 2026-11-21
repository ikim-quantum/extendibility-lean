import ExtendibilityPaper.Geometry.DoubledSourceLocal

/-!
# A compact double with no unshared physical overlap

If every physical overlap belongs to the actual gluing set, forgetting the
auxiliary height is injective. For compact pieces this is a homeomorphism
onto their literal physical union. The gluing set can be empty, and no
manifold, seam chart, or global injectivity for other doubles is asserted.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E : Type*} [MetricSpace E] {A B G W : Set E}

/-- Equal physical points in the gluing region represent the same source
point. This direction needs neither closedness nor nonemptiness of `G`. -/
theorem left_eq_right_of_mem_shared (x : A) (y : B)
    (hxy : x.val=y.val) (hxG : x.val∈G) :
    left A B G x=right A B G y := by
  apply Subtype.ext
  simp only [left,right,upper,lower]
  rw [←hxy,infDist_zero_of_mem hxG,neg_zero]

/-- If all physical collisions occur in the shared set, the literal
physical map of the double is injective. Empty overlaps are allowed. -/
theorem physical_injective_of_overlap_subset (hG : A∩B⊆G) :
    Function.Injective (physical A B G) := by
  intro z w he
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases exists_copy w with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact congrArg (left A B G) (Subtype.ext he)
  · change x.val=y.val at he
    exact left_eq_right_of_mem_shared x y he (hG ⟨x.property,he.symm ▸ y.property⟩)
  · change x.val=y.val at he
    exact (left_eq_right_of_mem_shared y x he.symm
      (hG ⟨y.property,he ▸ x.property⟩)).symm
  · exact congrArg (right A B G) (Subtype.ext he)

/-- Compactness turns this concrete continuous injection into a closed
embedding of the entire source. -/
theorem physical_isClosedEmbedding_of_overlap_subset
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) :
    IsClosedEmbedding (physical A B G) := by
  let := compactSpace_source (G := G) hA hB
  exact (continuous_physical A B G).isClosedEmbedding
    (physical_injective_of_overlap_subset hG)

/-- The genuine doubled source is homeomorphic to the physical union when
there are no unshared overlaps. Its forward map is the physical map. -/
def unionHomeomorph (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) :
    Source A B G ≃ₜ ↥(A∪B) :=
  (physical_isClosedEmbedding_of_overlap_subset hA hB hG).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_physical A B G))

@[simp] theorem unionHomeomorph_apply
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) (z : Source A B G) :
    (unionHomeomorph hA hB hG z).val=physical A B G z := rfl

@[simp] theorem unionHomeomorph_left
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) (x : A) :
    (unionHomeomorph hA hB hG (left A B G x)).val=x.val := rfl

@[simp] theorem unionHomeomorph_right
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) (x : B) :
    (unionHomeomorph hA hB hG (right A B G x)).val=x.val := rfl

@[simp] theorem unionHomeomorph_symm_left
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) (x : A) :
    (unionHomeomorph hA hB hG).symm ⟨x.val,Or.inl x.property⟩=left A B G x := by
  apply (unionHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

@[simp] theorem unionHomeomorph_symm_right
    (hA : IsCompact A) (hB : IsCompact B) (hG : A∩B⊆G) (x : B) :
    (unionHomeomorph hA hB hG).symm ⟨x.val,Or.inr x.property⟩=right A B G x := by
  apply (unionHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- In particular, doubling along the exact physical intersection produces
the physical union, including when that intersection is empty. -/
def exactOverlapHomeomorph (hA : IsCompact A) (hB : IsCompact B) :
    Source A B (A∩B) ≃ₜ ↥(A∪B) :=
  unionHomeomorph hA hB (Subset.refl _)

@[simp] theorem exactOverlapHomeomorph_apply
    (hA : IsCompact A) (hB : IsCompact B) (z : Source A B (A∩B)) :
    (exactOverlapHomeomorph hA hB z).val=physical A B (A∩B) z := rfl

/-- The same construction in an actual compact window. Only the two
restricted pieces must be compact, and overlap control is needed inside
that window alone. -/
def windowHomeomorph (hAW : IsCompact (A∩W)) (hBW : IsCompact (B∩W))
    (hG : (A∩B)∩W⊆G) :
    Source (A∩W) (B∩W) (G∩W) ≃ₜ ↥((A∪B)∩W) :=
  (unionHomeomorph (G := G∩W) hAW hBW (fun _ h => ⟨hG ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,h.1.2⟩)).trans
    (Homeomorph.setCongr (by ext x; simp only [mem_union,mem_inter_iff]; tauto))

@[simp] theorem windowHomeomorph_apply
    (hAW : IsCompact (A∩W)) (hBW : IsCompact (B∩W)) (hG : (A∩B)∩W⊆G)
    (z : Source (A∩W) (B∩W) (G∩W)) :
    (windowHomeomorph hAW hBW hG z).val=physical (A∩W) (B∩W) (G∩W) z := rfl

/-- A closed pair of pieces in a compact window satisfies the compactness
requirements without any boundedness assumption outside the window. -/
def compactWindowHomeomorph (hA : IsClosed A) (hB : IsClosed B)
    (hW : IsCompact W) (hG : (A∩B)∩W⊆G) :
    Source (A∩W) (B∩W) (G∩W) ≃ₜ ↥((A∪B)∩W) :=
  windowHomeomorph (hW.inter_left hA) (hW.inter_left hB) hG

@[simp] theorem compactWindowHomeomorph_apply
    (hA : IsClosed A) (hB : IsClosed B) (hW : IsCompact W) (hG : (A∩B)∩W⊆G)
    (z : Source (A∩W) (B∩W) (G∩W)) :
    (compactWindowHomeomorph hA hB hW hG z).val=
      physical (A∩W) (B∩W) (G∩W) z := rfl

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.left_eq_right_of_mem_shared,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_injective_of_overlap_subset,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_isClosedEmbedding_of_overlap_subset,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph_symm_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.unionHomeomorph_symm_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.exactOverlapHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.exactOverlapHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.windowHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.windowHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.compactWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.compactWindowHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
