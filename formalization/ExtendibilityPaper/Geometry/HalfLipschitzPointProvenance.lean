import ExtendibilityPaper.Geometry.HalfLipschitzPairProvenance
import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance

/-!
# The literal point pair and all positive-dimensional provenance

The two disk maps are the original physical sheet maps. Their intrinsic
bounded-component interior is exactly the transported graph lens, so changing
the presentation to a hemisphere pair changes none of the four regions.
-/

noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace StandardPointNearIdentityRecipe
variable {a R : ℝ}
variable (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)

/-- The actual physical hemisphere maps of the original recipe. -/
def halfLipschitzPair : HalfLipschitzPair 0 R where
  lower x := p.chart (x,p.lens.lower x)
  upper x := p.chart (x,p.lens.upper x)
  horizontal := p.horizontal
  radius_pos := p.radius_pos
  lower_nearflat := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Subsingleton.elim x y]
    simp
  upper_nearflat := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Subsingleton.elim x y]
    simp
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

@[simp] theorem halfLipschitzPair_lower (x : Ambient 0) :
    p.halfLipschitzPair.lower x=p.chart (x,p.lens.lower x) := rfl

@[simp] theorem halfLipschitzPair_upper (x : Ambient 0) :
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

end StandardPointNearIdentityRecipe

/-- Every concrete point recipe is a test in the intrinsic paired family. -/
theorem standardPointNearIdentityConfigurations_subset_halfLipschitzConfigurations
    (a R : ℝ) :
    standardPointNearIdentityConfigurations (Ambient 0) (Ambient 1) a R ⊆
      halfLipschitzConfigurations 0 a R := by
  rintro q ⟨p,rfl⟩
  exact ⟨p.halfLipschitzPair,p.halfLipschitzPair_configuration.symm⟩

/-- The actual scheduled tests belong to the paired family in every positive
ambient dimension, including the point-base branch. -/
theorem standardScheduledConfigurations_subset_halfLipschitzConfigurations
    (n : ℕ) (a R : ℝ) :
    standardScheduledConfigurations (n+1) a R ⊆ halfLipschitzConfigurations n a R := by
  cases n with
  | zero =>
    simpa only [standardScheduledConfigurations,↓reduceIte] using
      standardPointNearIdentityConfigurations_subset_halfLipschitzConfigurations a R
  | succ n =>
    have hdim : n+1+1≠1 := by omega
    have hsub : n+1+1-1=n+1 := by omega
    rw [standardScheduledConfigurations,ite_eq_right hdim,hsub]
    exact standardNearIdentityConfigurations_subset_halfLipschitzConfigurations (n+1) a R

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_lower,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_upper,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_lowerSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_upperSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_boundary,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_interior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.halfLipschitzPair_configuration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardPointNearIdentityConfigurations_subset_halfLipschitzConfigurations,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
