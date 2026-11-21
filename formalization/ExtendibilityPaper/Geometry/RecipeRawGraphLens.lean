import ExtendibilityPaper.Geometry.RawGraphLensTopology
import ExtendibilityPaper.Geometry.RecipeRoundedLensOriented

/-! # The raw graph lens is the actual normalized recipe interior

The coordinate sheets and the original recipe have literally the same
normalized boundary. Both explicit lens constructions are the bounded
complementary component, so their open interiors and closed fillings agree.
The comparison uses no integer degree or linking-number premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)
variable (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))

/-- Literal normalized physical coordinates, as a global homeomorphism. -/
def normalizedChart : (Ambient n × ℝ) ≃ₜ WithLp 2 (Ambient n × ℝ) :=
  (((p.chart.trans (Homeomorph.smulOfNeZero (p.scale⁻¹) (inv_ne_zero p.scale_pos.ne'))).trans
    e.symm.toHomeomorph).trans (WithLp.homeomorphProd 2 (Ambient n) ℝ).symm)

@[simp] theorem normalizedChart_apply (z : Ambient n × ℝ) :
    p.normalizedChart e z = WithLp.toLp 2 (e.symm (p.scale⁻¹ • p.chart z)) := rfl

@[simp] theorem normalizedChart_sheet (height : Ambient n → ℝ) (x : Ambient n) :
    p.normalizedChart e (x,height x) = WithLp.toLp 2 (p.coordinateSheet e height x) := rfl

/-- Each sheet, with the original closed-disk spin convention intact. -/
theorem normalizedChart_image_graphSheet (height : Ambient n → ℝ) :
    p.normalizedChart e '' graphSheetClosedBall height =
      WithLp.toLp 2 '' (p.coordinateSheet e height '' closedBall (0:Ambient n) 1) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change y=height x at hy
    subst y
    exact ⟨p.coordinateSheet e height x,⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨(x,height x),⟨mem_closedBall_zero_iff.mp hx,rfl⟩,rfl⟩

theorem normalizedChart_sphere_image :
    p.normalizedChart e '' range (graphSphereMap p.lens.lower p.lens.upper) =
      WithLp.toLp 2 '' (p.coordinateSheet e p.lens.lower '' closedBall (0:Ambient n) 1 ∪
        p.coordinateSheet e p.lens.upper '' closedBall (0:Ambient n) 1) := by
  rw [range_graphSphereMap p.lens.boundary_eq,image_union,
    normalizedChart_image_graphSheet,normalizedChart_image_graphSheet,image_union]

variable (hf : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet e p.lens.lower x-(x,0)) (closedBall (0:Ambient n) 1))
variable (hg : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet e p.lens.upper x-(x,0)) (closedBall (0:Ambient n) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph _ hf '' ball (0:Ambient n) 1,
  diskSheetGraphHeight _ hf z<diskSheetGraphHeight _ hg z)
include horder

/-- The strict raw lens is exactly the original recipe's open lens in
literal normalized coordinates, by uniqueness of the bounded component. -/
theorem normalizedChart_interior :
    p.normalizedChart e '' p.lens.interior = rawGraphInterior hf hg := by
  rw [p.lens.image_interior_eq_bounded_component_locus,
    rawGraphInterior_eq_bounded_component_locus hf hg (p.coordinateSheets_rim e) horder,
    normalizedChart_sphere_image]

/-- The corresponding closed filling, including both sheets and their rim. -/
theorem normalizedChart_closedLens :
    p.normalizedChart e '' p.lens.closedLens = rawGraphLens hf hg := by
  rw [← p.lens.closure_interior,Homeomorph.image_closure,
    normalizedChart_interior p e hf hg horder,
    rawGraphInterior_closure hf hg (p.coordinateSheets_rim e) horder]

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_apply,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_sheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_image_graphSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_sphere_image,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_interior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_closedLens] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
