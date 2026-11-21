import ExtendibilityPaper.Geometry.HalfLipschitzPair
import ExtendibilityPaper.Geometry.GraphLensBoundedComponent
import ExtendibilityPaper.Geometry.BoundedComplementHomeomorph
import ExtendibilityPaper.Geometry.OneDimensionalPairGeometry

/-! The intrinsic bounded-component interior of a one-dimensional hemisphere
pair is exactly the open segment between its two named endpoints. Their
separation is unrestricted, and their input/discarded labels are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry
open MicroRecipe

/-- Two distinct points on the actual physical line enclose exactly their
open segment, using bounded complementary components rather than degree. -/
theorem boundedComplementLocus_pair_eq_openSegment (x y : Ambient 1) (hxy : x≠y) :
    boundedComplementLocus ({x}∪{y}) = openSegment ℝ x y := by
  let g := OneDimensionalPairRecovery.lens x y hxy
  let e := OneDimensionalPairRecovery.chart x y hxy
  have hb : e '' range (graphSphereMap g.lower g.upper) = {x}∪{y} := by
    rw [range_graphSphereMap g.boundary_eq,image_union]
    exact congrArg₂ (· ∪ ·) (OneDimensionalPairRecovery.chart_lowerSheet x y hxy)
      (OneDimensionalPairRecovery.chart_upperSheet x y hxy)
  have hi := g.image_interior_eq_bounded_component_locus e
  rw [hb] at hi
  exact hi.symm.trans (OneDimensionalPairRecovery.chart_interior x y hxy)

namespace MicroRecipe.HalfLipschitzPair
variable {R : ℝ} (p : HalfLipschitzPair 0 R)

@[simp] theorem lowerSheet_eq_singleton : p.lowerSheet={p.lower 0} := by
  ext z
  constructor
  · rintro ⟨x,_,rfl⟩
    have hx : x=0 := Subsingleton.elim _ _
    simp only [hx,mem_singleton_iff]
  · rintro rfl
    exact ⟨0,mem_closedBall_self (by norm_num),rfl⟩

@[simp] theorem upperSheet_eq_singleton : p.upperSheet={p.upper 0} := by
  ext z
  constructor
  · rintro ⟨x,_,rfl⟩
    have hx : x=0 := Subsingleton.elim _ _
    simp only [hx,mem_singleton_iff]
  · rintro rfl
    exact ⟨0,mem_closedBall_self (by norm_num),rfl⟩

theorem lower_ne_upper : p.lower 0≠p.upper 0 := by
  intro he
  have hd := disjoint_openDiskImages_of_gluedDiskSphereMap_injective
    p.lower p.upper p.sphere_injective
  exact Set.disjoint_left.mp hd
    ⟨0,mem_ball_self (by norm_num),rfl⟩
    ⟨0,mem_ball_self (by norm_num),he.symm⟩

theorem interior_eq_openSegment : p.interior=openSegment ℝ (p.lower 0) (p.upper 0) := by
  change boundedComplementLocus p.boundary = _
  rw [boundary,p.lowerSheet_eq_singleton,p.upperSheet_eq_singleton]
  exact boundedComplementLocus_pair_eq_openSegment _ _ p.lower_ne_upper

/-- Every region is the literal named-endpoint recipe, at arbitrary thickness. -/
theorem configuration_eq_fromRegions (a : ℝ) :
    p.configuration a = Configuration.fromRegions
      (openSegment ℝ (p.lower 0) (p.upper 0)) (ball (p.lower 0) a) (ball (p.upper 0) a) := by
  rw [configuration,p.interior_eq_openSegment,p.lowerSheet_eq_singleton,
    p.upperSheet_eq_singleton,thickening_singleton,thickening_singleton]

end MicroRecipe.HalfLipschitzPair
end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.boundedComplementLocus_pair_eq_openSegment,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.lowerSheet_eq_singleton,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.upperSheet_eq_singleton,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.lower_ne_upper,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_openSegment,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_eq_fromRegions] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
