import ExtendibilityPaper.Geometry.MicroRecipePhysicalGate
import ExtendibilityPaper.Geometry.MicroRecipeNormalFrame

/-!
# Physical graph-recipe gates in actual normal coordinates

Orthogonal normal coordinates supply the inverse-chart bound rather than
requiring it as additional input. A physical buffer of two thickness radii
corresponds to the normalized height buffer `2*a/r`.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

open TameGrowth

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A normal-coordinate graph recipe has the manuscript's physical two-radius
safety margins. All input and forbidden neighborhoods use the ambient norm. -/
theorem normal_configuration_transforms (n : F) (hn : ‖n‖ = 1)
    (g : GraphLens (normalHyperplane n)) (center : F) (r : ℝ) (hr : 0 < r)
    {a : ℝ} (ha : 0 < a)
    (hoff : ∀ x, 1 < ‖x‖ → g.lower x = g.upper x) :
    let q := g.configuration (GraphFrame.normal n hn) center r a
    q.toGate.Transforms
      (physicalMap (GraphFrame.normal n hn) center r ''
        subgraph (fun x => g.lower x + 2 * a / r))
      (physicalMap (GraphFrame.normal n hn) center r ''
        subgraph (fun x => g.upper x - 2 * a / r)) := by
  have hK : 0 < (Real.toNNReal r)⁻¹ := inv_pos.mpr (Real.toNNReal_pos.mpr hr)
  have h := g.configuration_transforms_physical_subgraphs
    (GraphFrame.normal n hn) center r hr.ne' ha hK
    (normal_physicalHomeomorph_symm_lipschitz n hn center r hr) hoff
  simpa only [NNReal.coe_inv, Real.coe_toNNReal r hr.le,
    show 2 * r⁻¹ * a = 2 * a / r by ring] using h

/-- Enlarging the available physical input and shrinking the requested output
preserves this genuine microscopic gate transformation. -/
theorem normal_configuration_transforms_of_bounds (n : F) (hn : ‖n‖ = 1)
    (g : GraphLens (normalHyperplane n)) (center : F) (r : ℝ) (hr : 0 < r)
    {a : ℝ} (ha : 0 < a)
    (hoff : ∀ x, 1 < ‖x‖ → g.lower x = g.upper x)
    {Y Y' : Set F}
    (hY : physicalMap (GraphFrame.normal n hn) center r ''
      subgraph (fun x => g.lower x + 2 * a / r) ⊆ Y)
    (hY' : Y' ⊆ physicalMap (GraphFrame.normal n hn) center r ''
      subgraph (fun x => g.upper x - 2 * a / r)) :
    let q := g.configuration (GraphFrame.normal n hn) center r a
    q.toGate.Transforms Y Y' :=
  (normal_configuration_transforms n hn g center r hr ha hoff).mono hY hY'

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
