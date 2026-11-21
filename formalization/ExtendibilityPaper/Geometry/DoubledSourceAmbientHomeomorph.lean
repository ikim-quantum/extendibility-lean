import ExtendibilityPaper.Geometry.DoubledCompactSourceDescend

/-!
# Ambient transport of the actual labeled compact double

An ambient homeomorphism transports both native pieces and their shared
region. The induced source homeomorphism retains the left/right occurrence
and recomputes its distance label in the new shared set. No physical
injectivity of the whole double is assumed.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E F : Type*} [MetricSpace E] [MetricSpace F]
variable {A B G : Set E} (e : E≃ₜF) (hG : IsClosed G) (hne : G.Nonempty)

include hG hne in
private theorem ambientCopy_compatible :
    ∀(x:A)(y:B), left A B G x=right A B G y →
      left (e '' A) (e '' B) (e '' G) ⟨e x.val,mem_image_of_mem e x.property⟩=
        right (e '' A) (e '' B) (e '' G) ⟨e y.val,mem_image_of_mem e y.property⟩ := by
  intro x y hxy
  obtain ⟨hxy,hxG⟩ := (left_eq_right_iff hG hne x y).mp hxy
  exact (left_eq_right_iff (e.isClosedMap _ hG) (hne.image e) _ _).mpr
    ⟨congrArg e hxy,mem_image_of_mem e hxG⟩

/-- Literal transport on the original source quotient, defined by its two
native-copy maps. -/
def ambientCopyMap : Source A B G → Source (e '' A) (e '' B) (e '' G) :=
  descend
    (fun x => left _ _ _ ⟨e x.val,mem_image_of_mem e x.property⟩)
    (fun y => right _ _ _ ⟨e y.val,mem_image_of_mem e y.property⟩)

include hG hne in
@[simp] theorem ambientCopyMap_left (x : A) :
    ambientCopyMap e (left A B G x)=
      left _ _ _ ⟨e x.val,mem_image_of_mem e x.property⟩ :=
  descend_left _ _ (ambientCopy_compatible e hG hne) x

include hG hne in
@[simp] theorem ambientCopyMap_right (x : B) :
    ambientCopyMap e (right A B G x)=
      right _ _ _ ⟨e x.val,mem_image_of_mem e x.property⟩ :=
  descend_right _ _ (ambientCopy_compatible e hG hne) x

include hG hne in
theorem ambientCopyMap_physical (z : Source A B G) :
    physical _ _ _ (ambientCopyMap e z)=e (physical A B G z) := by
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [ambientCopyMap_left e hG hne]
    rfl
  · rw [ambientCopyMap_right e hG hne]
    rfl

include hG hne in
theorem ambientCopyMap_bijective : Function.Bijective (ambientCopyMap (A:=A) (B:=B) (G:=G) e) := by
  constructor
  · intro z w hzw
    have hphys : physical A B G z=physical A B G w := e.injective (by
      simpa only [ambientCopyMap_physical e hG hne] using congrArg (physical _ _ _) hzw)
    rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases exists_copy w with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg (left A B G) (Subtype.ext hphys)
    · rw [ambientCopyMap_left e hG hne,ambientCopyMap_right e hG hne] at hzw
      have hxG := ((left_eq_right_iff (e.isClosedMap _ hG) (hne.image e) _ _).mp hzw).2
      obtain ⟨u,hu,he⟩ := hxG
      have hux : u=x.val := e.injective he
      exact (left_eq_right_iff hG hne x y).mpr ⟨hphys,hux ▸ hu⟩
    · rw [ambientCopyMap_right e hG hne,ambientCopyMap_left e hG hne] at hzw
      have hyG := ((left_eq_right_iff (e.isClosedMap _ hG) (hne.image e) _ _).mp hzw.symm).2
      obtain ⟨u,hu,he⟩ := hyG
      have huy : u=y.val := e.injective he
      exact ((left_eq_right_iff hG hne y x).mpr ⟨hphys.symm,huy ▸ hu⟩).symm
    · exact congrArg (right A B G) (Subtype.ext hphys)
  · intro z
    rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · obtain ⟨y,hy,he⟩ := x.property
      refine ⟨left A B G ⟨y,hy⟩,?_⟩
      rw [ambientCopyMap_left e hG hne]
      exact congrArg (left _ _ _) (Subtype.ext he)
    · obtain ⟨y,hy,he⟩ := x.property
      refine ⟨right A B G ⟨y,hy⟩,?_⟩
      rw [ambientCopyMap_right e hG hne]
      exact congrArg (right _ _ _) (Subtype.ext he)

include hG hne in
theorem continuous_ambientCopyMap (hA : IsCompact A) (hB : IsCompact B) :
    Continuous (ambientCopyMap (A:=A) (B:=B) (G:=G) e) := by
  apply continuous_descend hA hB
  · exact (continuous_left _ _ _).comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact (continuous_right _ _ _).comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact ambientCopy_compatible e hG hne

/-- The actual occurrence-preserving source homeomorphism induced by the
ambient change of coordinates. -/
def ambientHomeomorph (hA : IsCompact A) (hB : IsCompact B) :
    Source A B G ≃ₜ Source (e '' A) (e '' B) (e '' G) := by
  let := compactSpace_source (G:=G) hA hB
  exact Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective (ambientCopyMap e) (ambientCopyMap_bijective e hG hne))
    (continuous_ambientCopyMap e hG hne hA hB)

@[simp] theorem ambientHomeomorph_left (hA : IsCompact A) (hB : IsCompact B) (x : A) :
    ambientHomeomorph e hG hne hA hB (left A B G x)=
      left _ _ _ ⟨e x.val,mem_image_of_mem e x.property⟩ :=
  ambientCopyMap_left e hG hne x

@[simp] theorem ambientHomeomorph_right (hA : IsCompact A) (hB : IsCompact B) (x : B) :
    ambientHomeomorph e hG hne hA hB (right A B G x)=
      right _ _ _ ⟨e x.val,mem_image_of_mem e x.property⟩ :=
  ambientCopyMap_right e hG hne x

@[simp] theorem ambientHomeomorph_physical (hA : IsCompact A) (hB : IsCompact B) (z : Source A B G) :
    physical _ _ _ (ambientHomeomorph e hG hne hA hB z)=e (physical A B G z) :=
  ambientCopyMap_physical e hG hne z

@[simp] theorem ambientHomeomorph_symm_physical (hA : IsCompact A) (hB : IsCompact B)
    (z : Source (e '' A) (e '' B) (e '' G)) :
    physical A B G ((ambientHomeomorph e hG hne hA hB).symm z)=e.symm (physical _ _ _ z) := by
  have hh := ambientHomeomorph_physical e hG hne hA hB ((ambientHomeomorph e hG hne hA hB).symm z)
  rw [Homeomorph.apply_symm_apply] at hh
  apply e.injective
  rw [e.apply_symm_apply]
  exact hh.symm

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientCopyMap_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientCopyMap_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientCopyMap_physical,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientCopyMap_bijective,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.continuous_ambientCopyMap,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientHomeomorph,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientHomeomorph_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientHomeomorph_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientHomeomorph_physical,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.ambientHomeomorph_symm_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
