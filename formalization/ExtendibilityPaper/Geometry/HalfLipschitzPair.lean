import ExtendibilityPaper.Geometry.RecipeRoundedLensData
import ExtendibilityPaper.Geometry.RegionConfiguration

/-! # The actual pair of near-flat hemispheres

Only the manuscript's analytic and embedding hypotheses are stored: a common
horizontal isometry, half-Lipschitz deviations, agreement on the rim, and
injectivity of the glued sphere. No global chart or affine fibers are required.
The enclosed interior is defined intrinsically by bounded complementary
components, independently of a choice of graph coordinates.
-/

noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe

structure HalfLipschitzPair (n : ℕ) (R : ℝ) where
  lower : Ambient n → Ambient (n+1)
  upper : Ambient n → Ambient (n+1)
  horizontal : Ambient n →ₗᵢ[ℝ] Ambient (n+1)
  radius_pos : 0<R
  lower_nearflat : LipschitzOnWith (1/2)
    (normalizedSheetDeviation (R/6) lower horizontal) (closedBall (0:Ambient n) 1)
  upper_nearflat : LipschitzOnWith (1/2)
    (normalizedSheetDeviation (R/6) upper horizontal) (closedBall (0:Ambient n) 1)
  rim : EqOn lower upper (sphere (0:Ambient n) 1)
  sphere_injective : Function.Injective (gluedDiskSphereMap lower upper)

namespace HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

def scale (_p : HalfLipschitzPair n R) : ℝ := R/6

theorem scale_pos : 0<p.scale := div_pos p.radius_pos (by norm_num)

def lowerSheet : Set (Ambient (n+1)) := p.lower '' closedBall 0 1
def upperSheet : Set (Ambient (n+1)) := p.upper '' closedBall 0 1
def boundary : Set (Ambient (n+1)) := p.lowerSheet ∪ p.upperSheet

def interior : Set (Ambient (n+1)) :=
  {x | x∉p.boundary ∧ Bornology.IsBounded (connectedComponentIn p.boundaryᶜ x)}

def configuration (a : ℝ) : Configuration (Ambient (n+1)) :=
  Configuration.fromRegions p.interior (thickening a p.lowerSheet) (thickening a p.upperSheet)

end HalfLipschitzPair

/-- The full paired-hemisphere family, with no auxiliary coordinate witness. -/
def halfLipschitzConfigurations (n : ℕ) (a R : ℝ) : Set (Configuration (Ambient (n+1))) :=
  {q | ∃p : HalfLipschitzPair n R, q=p.configuration a}

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.scale_pos,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.halfLipschitzConfigurations] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
