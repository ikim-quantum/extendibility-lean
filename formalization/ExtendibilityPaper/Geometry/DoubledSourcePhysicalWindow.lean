import ExtendibilityPaper.Geometry.DoubledClosedExactOverlap
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# True physical windows in the original doubled source

Only the domain is restricted: every source occurrence keeps the auxiliary
height determined by the original gluing set G. Closedness of the physical
pieces makes the physical map closed, and target restriction preserves this
property for arbitrary windows. Overlap control is imposed only in the window.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource

variable {E : Type*} [MetricSpace E] {A B G W : Set E}

/-- The literal restriction of the original source, with no new gluing distances. -/
abbrev PhysicalWindow (A B G W : Set E) := {z : Source A B G // physical A B G z ∈ W}

theorem physical_mem_union (z : Source A B G) : physical A B G z ∈ A ∪ B := by
  rw [← range_physical A B G]
  exact ⟨z,rfl⟩

/-- Local overlap control suffices for physical injectivity over the window;
the shared set can be empty or nonclosed. -/
theorem physical_injOn_window (hG : (A ∩ B) ∩ W ⊆ G) :
    InjOn (physical A B G) (physical A B G ⁻¹' W) := by
  intro z hz w hw he
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases exists_copy w with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact congrArg (left A B G) (Subtype.ext he)
  · change x.val = y.val at he
    exact left_eq_right_of_mem_shared x y he
      (hG ⟨⟨x.property,he.symm ▸ y.property⟩,hz⟩)
  · change x.val = y.val at he
    exact (left_eq_right_of_mem_shared y x he.symm
      (hG ⟨⟨y.property,he ▸ x.property⟩,hw⟩)).symm
  · exact congrArg (right A B G) (Subtype.ext he)

/-- The actual physical map of the original source window, corestricted to
its exact physical union window. -/
def physicalWindowMap (z : PhysicalWindow A B G W) : ↥((A ∪ B) ∩ W) :=
  ⟨physical A B G z.val,physical_mem_union z.val,z.property⟩

theorem continuous_physicalWindowMap : Continuous (physicalWindowMap (A := A) (B := B) (G := G) (W := W)) :=
  ((continuous_physical A B G).comp continuous_subtype_val).subtype_mk _

theorem physicalWindowMap_injective (hG : (A ∩ B) ∩ W ⊆ G) :
    Function.Injective (physicalWindowMap (A := A) (B := B) (G := G) (W := W)) := by
  intro z w he
  apply Subtype.ext
  exact physical_injOn_window hG z.property w.property (congrArg Subtype.val he)

theorem physicalWindowMap_surjective :
    Function.Surjective (physicalWindowMap (A := A) (B := B) (G := G) (W := W)) := by
  rintro ⟨x,hx,hW⟩
  rcases hx with hx | hx
  · exact ⟨⟨left A B G ⟨x,hx⟩,hW⟩,rfl⟩
  · exact ⟨⟨right A B G ⟨x,hx⟩,hW⟩,rfl⟩

/-- Closed maps restrict over arbitrary target subsets, so this conclusion
requires neither a closed window nor a compact one. -/
theorem physicalWindowMap_isClosedMap (hA : IsClosed A) (hB : IsClosed B) :
    IsClosedMap (physicalWindowMap (A := A) (B := B) (G := G) (W := W)) := by
  have he : physical A B G ⁻¹' W = physical A B G ⁻¹' ((A ∪ B) ∩ W) := by
    ext z
    exact (and_iff_right (physical_mem_union z)).symm
  let e := Homeomorph.setCongr he
  exact ((physical_isClosedMap_of_isClosed hA hB).restrictPreimage ((A ∪ B) ∩ W)).comp e.isClosedMap

/-- The actual global source restricted to a physical window is homeomorphic
to the literal union there. Unshared duplicate fibers elsewhere are retained. -/
def physicalWindowHomeomorph (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) : PhysicalWindow A B G W ≃ₜ ↥((A ∪ B) ∩ W) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_physicalWindowMap
    (physicalWindowMap_injective hG) (physicalWindowMap_isClosedMap hA hB)).isEmbedding.toHomeomorphOfSurjective
    physicalWindowMap_surjective

@[simp] theorem physicalWindowHomeomorph_apply (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (z : PhysicalWindow A B G W) :
    (physicalWindowHomeomorph hA hB hG z).val = physical A B G z.val := rfl

@[simp] theorem physicalWindowHomeomorph_left (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : A) (hxW : x.val ∈ W) :
    (physicalWindowHomeomorph hA hB hG ⟨left A B G x,hxW⟩).val = x.val := rfl

@[simp] theorem physicalWindowHomeomorph_right (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : B) (hxW : x.val ∈ W) :
    (physicalWindowHomeomorph hA hB hG ⟨right A B G x,hxW⟩).val = x.val := rfl

@[simp] theorem physicalWindowHomeomorph_symm_left (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : A) (hxW : x.val ∈ W) :
    (physicalWindowHomeomorph hA hB hG).symm ⟨x.val,Or.inl x.property,hxW⟩ =
      ⟨left A B G x,hxW⟩ := by
  apply (physicalWindowHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

@[simp] theorem physicalWindowHomeomorph_symm_right (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : B) (hxW : x.val ∈ W) :
    (physicalWindowHomeomorph hA hB hG).symm ⟨x.val,Or.inr x.property,hxW⟩ =
      ⟨right A B G x,hxW⟩ := by
  apply (physicalWindowHomeomorph hA hB hG).injective
  rw [Homeomorph.apply_symm_apply]
  rfl


/-- The original physical map corestricted to its complete physical image. -/
def physicalUnionMap (z : Source A B G) : ↥(A ∪ B) := ⟨physical A B G z,physical_mem_union z⟩

theorem physicalUnionMap_surjective :
    Function.Surjective (physicalUnionMap (A := A) (B := B) (G := G)) := by
  rintro ⟨x,hx | hx⟩
  · exact ⟨left A B G ⟨x,hx⟩,rfl⟩
  · exact ⟨right A B G ⟨x,hx⟩,rfl⟩

/-- A total physical section exists even if the full source is empty;
no arbitrary point of the source needs to be supplied. -/
def physicalUnionSection : ↥(A ∪ B) → Source A B G := Function.surjInv physicalUnionMap_surjective

@[simp] theorem physicalUnionMap_section (x : ↥(A ∪ B)) :
    physicalUnionMap (physicalUnionSection (G := G) x) = x :=
  Function.rightInverse_surjInv physicalUnionMap_surjective x

@[simp] theorem physicalUnionSection_physical (x : ↥(A ∪ B)) :
    physical A B G (physicalUnionSection (G := G) x) = x.val :=
  congrArg Subtype.val (physicalUnionMap_section (G := G) x)

theorem physicalWindowHomeomorph_symm_val (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : ↥(A ∪ B)) (hxW : x.val ∈ W) :
    ((physicalWindowHomeomorph hA hB hG).symm ⟨x.val,x.property,hxW⟩).val =
      physicalUnionSection (G := G) x := by
  apply physical_injOn_window hG
  · exact ((physicalWindowHomeomorph hA hB hG).symm ⟨x.val,x.property,hxW⟩).property
  · change physical A B G (physicalUnionSection x) ∈ W
    rw [physicalUnionSection_physical]
    exact hxW
  · rw [physicalUnionSection_physical]
    exact congrArg Subtype.val ((physicalWindowHomeomorph hA hB hG).apply_symm_apply _)

/-- The actual global section is continuous on any physical window with
only shared overlaps. No continuity is asserted at other double fibers. -/
theorem continuousOn_physicalUnionSection (hA : IsClosed A) (hB : IsClosed B)
    (hG : (A ∩ B) ∩ W ⊆ G) :
    ContinuousOn (physicalUnionSection (A := A) (B := B) (G := G))
      {x : ↥(A ∪ B) | x.val ∈ W} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hcoord : Continuous (fun x : {x : ↥(A ∪ B) | x.val ∈ W} =>
      (⟨x.val.val,x.val.property,x.property⟩ : ↥((A ∪ B) ∩ W))) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h := continuous_subtype_val.comp ((physicalWindowHomeomorph hA hB hG).symm.continuous.comp hcoord)
  apply h.congr
  intro x
  exact physicalWindowHomeomorph_symm_val hA hB hG x.val x.property

/-- For an open window, the native doubled source has an actual physical
open partial homeomorphism into the physical union. The source still
contains both distinct occurrences at every unshared overlap outside W. -/
def physicalWindowChart (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) : OpenPartialHomeomorph (Source A B G) ↥(A ∪ B) where
  toFun := physicalUnionMap
  invFun := physicalUnionSection
  source := physical A B G ⁻¹' W
  target := {x : ↥(A ∪ B) | x.val ∈ W}
  map_source' _ hz := hz
  map_target' x hx := by
    change physical A B G (physicalUnionSection x) ∈ W
    rwa [physicalUnionSection_physical]
  left_inv' z hz := by
    apply physical_injOn_window hG
    · change physical A B G (physicalUnionSection (physicalUnionMap z)) ∈ W
      rw [physicalUnionSection_physical]
      exact hz
    · exact hz
    · exact physicalUnionSection_physical (physicalUnionMap z)
  right_inv' x _ := physicalUnionMap_section x
  open_source := hW.preimage (continuous_physical A B G)
  open_target := hW.preimage continuous_subtype_val
  continuousOn_toFun := ((continuous_physical A B G).subtype_mk _).continuousOn
  continuousOn_invFun := continuousOn_physicalUnionSection hA hB hG

@[simp] theorem physicalWindowChart_source (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) :
    (physicalWindowChart hA hB hW hG).source = physical A B G ⁻¹' W := rfl

@[simp] theorem physicalWindowChart_target (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) :
    (physicalWindowChart hA hB hW hG).target = {x : ↥(A ∪ B) | x.val ∈ W} := rfl

@[simp] theorem physicalWindowChart_apply (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) (z : Source A B G) :
    (physicalWindowChart hA hB hW hG z).val = physical A B G z := rfl

theorem physicalWindowChart_symm_left (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : A) (hxW : x.val ∈ W) :
    (physicalWindowChart hA hB hW hG).symm ⟨x.val,Or.inl x.property⟩ = left A B G x := by
  exact (physicalWindowChart hA hB hW hG).left_inv (x := left A B G x) hxW

theorem physicalWindowChart_symm_right (hA : IsClosed A) (hB : IsClosed B) (hW : IsOpen W)
    (hG : (A ∩ B) ∩ W ⊆ G) (x : B) (hxW : x.val ∈ W) :
    (physicalWindowChart hA hB hW hG).symm ⟨x.val,Or.inr x.property⟩ = right A B G x := by
  exact (physicalWindowChart hA hB hW hG).left_inv (x := right A B G x) hxW

end ExtendibilityPaper.Geometry.DoubledCompactSource


open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_injOn_window,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowMap_isClosedMap,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowHomeomorph_symm_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowHomeomorph_symm_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.continuousOn_physicalUnionSection,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart_source,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart_target,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart_symm_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physicalWindowChart_symm_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
