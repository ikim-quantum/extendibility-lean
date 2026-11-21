import ExtendibilityPaper.Geometry.HalfLipschitzPair
import ExtendibilityPaper.Geometry.GraphLensBoundedComponent

/-!
# The literal hemisphere pair of a standard graph recipe

The two disk maps are the original physical sheet maps. Their intrinsic
bounded-component interior is exactly the transported graph lens, so changing
the presentation to a hemisphere pair changes none of the four regions.
-/

noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace StandardNearIdentityRecipe
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)

/-- The actual physical hemisphere maps of the original recipe. -/
def halfLipschitzPair : HalfLipschitzPair n R where
  lower x := p.chart (x,p.lens.lower x)
  upper x := p.chart (x,p.lens.upper x)
  horizontal := p.horizontal
  radius_pos := p.radius_pos
  lower_nearflat := p.lower_nearflat
  upper_nearflat := p.upper_nearflat
  rim := by
    intro x hx
    dsimp only
    rw [p.lens.boundary_eq x (mem_sphere_zero_iff_norm.mp hx)]
  sphere_injective := by
    have heq : gluedDiskSphereMap
        (fun x => p.chart (x,p.lens.lower x))
        (fun x => p.chart (x,p.lens.upper x)) = p.sphereMap := by
      funext z
      simp only [gluedDiskSphereMap,sphereMap,GraphLens.pushforwardSphereMap,
        Function.comp_def,graphSphereMap]
      split <;> rfl
    rw [heq]
    exact p.isEmbedding_sphereMap.injective

@[simp] theorem halfLipschitzPair_lower (x : Ambient n) :
    p.halfLipschitzPair.lower x=p.chart (x,p.lens.lower x) := rfl

@[simp] theorem halfLipschitzPair_upper (x : Ambient n) :
    p.halfLipschitzPair.upper x=p.chart (x,p.lens.upper x) := rfl

@[simp] theorem halfLipschitzPair_lowerSheet :
    p.halfLipschitzPair.lowerSheet=p.lowerSheet := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,p.lens.lower x),⟨mem_closedBall_zero_iff.mp hx,rfl⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    dsimp only at hx ht
    exact ⟨x,mem_closedBall_zero_iff.mpr hx,by change p.chart (x,p.lens.lower x)=p.chart (x,t); rw [ht]⟩

@[simp] theorem halfLipschitzPair_upperSheet :
    p.halfLipschitzPair.upperSheet=p.upperSheet := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,p.lens.upper x),⟨mem_closedBall_zero_iff.mp hx,rfl⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    dsimp only at hx ht
    exact ⟨x,mem_closedBall_zero_iff.mpr hx,by change p.chart (x,p.lens.upper x)=p.chart (x,t); rw [ht]⟩

@[simp] theorem halfLipschitzPair_boundary :
    p.halfLipschitzPair.boundary=range p.sphereMap := by
  rw [HalfLipschitzPair.boundary,p.halfLipschitzPair_lowerSheet,
    p.halfLipschitzPair_upperSheet,p.range_sphereMap]

/-- The intrinsic complementary-component definition selects the original
physical lens, without a separate choice of an enclosed region. -/
@[simp] theorem halfLipschitzPair_interior :
    p.halfLipschitzPair.interior=p.interior := by
  rw [HalfLipschitzPair.interior,p.halfLipschitzPair_boundary]
  rw [sphereMap,GraphLens.pushforwardSphereMap,range_comp]
  exact (p.lens.image_interior_eq_bounded_component_locus p.chart).symm

/-- Every original region, with its original thickness, is preserved. -/
@[simp] theorem halfLipschitzPair_configuration :
    p.halfLipschitzPair.configuration a=p.configuration := by
  rw [HalfLipschitzPair.configuration,p.halfLipschitzPair_interior,
    p.halfLipschitzPair_lowerSheet,p.halfLipschitzPair_upperSheet]
  rfl

end StandardNearIdentityRecipe

/-- Every concrete standard recipe is a test in the intrinsic paired family. -/
theorem standardNearIdentityConfigurations_subset_halfLipschitzConfigurations
    (n : ℕ) (a R : ℝ) :
    standardNearIdentityConfigurations (Ambient n) (Ambient (n+1)) a R ⊆
      halfLipschitzConfigurations n a R := by
  rintro q ⟨p,rfl⟩
  exact ⟨p.halfLipschitzPair,p.halfLipschitzPair_configuration.symm⟩

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_lower,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_upper,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_lowerSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_upperSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_boundary,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_interior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.halfLipschitzPair_configuration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardNearIdentityConfigurations_subset_halfLipschitzConfigurations] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
