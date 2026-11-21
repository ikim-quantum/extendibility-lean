import ExtendibilityPaper.Degree.BrouwerNormalization
import ExtendibilityPaper.Geometry.HalfLipschitzPairLinking
import ExtendibilityPaper.Geometry.SmoothDiskLinking

/-!
# The manuscript interior for the constructed Brouwer degree

These comparisons use the analytic integer degree directly. There is no
degree-theory parameter: both the literal linking interior and the native
geometric interior have been constructed. The equalities preserve each
original configuration, including its open thickenings and closed sheets.
-/

noncomputable section
open Set
namespace ExtendibilityPaper.Geometry
open MicroRecipe Degree

namespace MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

/-- The bounded-component interior is exactly the nonzero integer
Brouwer linking-degree interior of the original glued sphere. -/
theorem interior_eq_brouwerLinkingInterior :
    p.interior = linkingInterior (brouwerDegree (Ambient (n+1)))
      p.sphereMapCM (sphereHomeoAmbient n) :=
  p.interior_eq_linkingInterior (brouwerDegree (Ambient (n+1)))

/-- Off the original sphere, its actual integer linking degree is `0`,
`1`, or `-1`; this uses the constructed interior/exterior Gauss homotopies. -/
theorem brouwerLinkingDegree_values (x : Ambient (n+1))
    (h : ∀ z, p.sphereMapCM z ≠ x) :
    let k := (brouwerDegree (Ambient (n+1))).deg
      ((gaussMap p.sphereMapCM x h).comp (sphereHomeoAmbient n).symm.toContinuousMap)
    k = 0 ∨ k = 1 ∨ k = -1 := by
  rcases p.gauss_dichotomy x h with hn | ⟨e, he⟩
  · exact Or.inl ((brouwerDegree _).deg_eq_zero_of_nullhomotopic (hn.comp_left _))
  · exact Or.inr (brouwerDegree_of_homotopic_homeomorph e he)

end MicroRecipe.HalfLipschitzPair

/-- The literal microscopic recipe using the constructed integer degree
equals the original half-Lipschitz-pair configuration. -/
theorem MicroRecipe.brouwerPairConfiguration_eq {n : ℕ} {R : ℝ}
    (p : HalfLipschitzPair n R) (a : ℝ) :
    manuscriptPairConfiguration (brouwerDegree (Ambient (n+1))) p a = p.configuration a :=
  manuscriptPairConfiguration_eq _ p a

/-- Equality of the complete microscopic families for the actual degree. -/
theorem MicroRecipe.brouwerConfigurations_eq (n : ℕ) (a R : ℝ) :
    manuscriptConfigurations n (brouwerDegree (Ambient (n+1))) a R =
      halfLipschitzConfigurations n a R :=
  manuscriptConfigurations_eq n _ a R

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The physical smooth-disk interior is the linking interior for the
constructed integer Brouwer degree. -/
theorem interior_image_eq_brouwerLinkingInterior :
    interior F.image = linkingInterior (brouwerDegree (Ambient d))
      F.boundaryContinuous (SmoothDiskGauss.sphereParam d) :=
  F.interior_image_eq_linkingInterior (brouwerDegree (Ambient d))

/-- Equality of the literal smooth target with its native configuration,
with no degree record supplied by the caller. -/
theorem brouwerSmoothConfiguration_eq (i : Fin d) (a : ℝ) :
    F.manuscriptSmoothConfiguration (brouwerDegree (Ambient d)) i a = F.configuration i a :=
  F.manuscriptSmoothConfiguration_eq _ i a

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_brouwerLinkingInterior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.brouwerLinkingDegree_values,
      ``ExtendibilityPaper.Geometry.MicroRecipe.brouwerPairConfiguration_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.brouwerConfigurations_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_eq_brouwerLinkingInterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.brouwerSmoothConfiguration_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
