import ExtendibilityPaper.Geometry.TameGrowthProjection
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Height slope from a quarter normal cap

The normal variation estimate controls the height component of every tangent
vector by one third of its horizontal component.  For an actual differentiable
graph over a convex set, the mean value theorem turns this into a height
Lipschitz bound.  The last theorem obtains the projected derivative identity
from the graph's projection equation, rather than assuming that identity.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quarter normal cap gives a one-third ratio between the height and
horizontal components of a tangent vector. -/
theorem abs_inner_le_third_horizontalProjection {n n₀ v : E}
    (hn₀ : ‖n₀‖ = 1) (hv : inner ℝ n v = 0) (hn : ‖n - n₀‖ ≤ 1 / 4) :
    |inner ℝ n₀ v| ≤ (1 / 3 : ℝ) * ‖horizontalProjection n₀ v‖ := by
  have hi := abs_inner_le_normal_variation hv hn
  have hp := horizontalProjection_lower_bound hn₀ hv hn
  nlinarith

/-- The derivative of graph height has norm at most one third when its
ambient derivative projects to the identity and stays tangent to a normal
in the quarter cap. -/
theorem graph_height_derivative_norm_le {n₀ n : E} (hn₀ : ‖n₀‖ = 1)
    (D : normalHyperplane n₀ →L[ℝ] E)
    (hproj : (projectionToHyperplane n₀ hn₀).comp D =
      ContinuousLinearMap.id ℝ (normalHyperplane n₀))
    (horth : ∀ v, inner ℝ n (D v) = 0) (hcap : ‖n - n₀‖ ≤ 1 / 4) :
    ‖(innerSL ℝ n₀).comp D‖ ≤ (1 / 3 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hp : horizontalProjection n₀ (D v) = (v : E) :=
    congrArg Subtype.val (congrArg (fun A : normalHyperplane n₀ →L[ℝ]
      normalHyperplane n₀ => A v) hproj)
  have h := abs_inner_le_third_horizontalProjection hn₀ (horth v) hcap
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Real.norm_eq_abs, hp, Submodule.norm_coe] using h

/-- Mean value estimate for the height of a graph over a convex set. -/
theorem graph_height_lipschitzOnWith {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {s : Set (normalHyperplane n₀)} {g : normalHyperplane n₀ → E}
    {D : normalHyperplane n₀ → normalHyperplane n₀ →L[ℝ] E}
    {n : normalHyperplane n₀ → E} (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x)
    (hproj : ∀ x ∈ s, (projectionToHyperplane n₀ hn₀).comp (D x) =
      ContinuousLinearMap.id ℝ (normalHyperplane n₀))
    (horth : ∀ x ∈ s, ∀ v, inner ℝ (n x) (D x v) = 0)
    (hcap : ∀ x ∈ s, ‖n x - n₀‖ ≤ 1 / 4) :
    LipschitzOnWith (1 / 3 : ℝ≥0) (fun x => inner ℝ n₀ (g x)) s := by
  apply Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun x => (innerSL ℝ n₀).comp (D x)) _ _ hs
  · intro x hx
    exact (innerSL ℝ n₀).hasFDerivAt.comp_hasFDerivWithinAt x (hg x hx)
  · intro x hx
    exact_mod_cast graph_height_derivative_norm_le hn₀ (D x)
      (hproj x hx) (horth x hx) (hcap x hx)

/-- The graph projection equation itself supplies the projected derivative
identity, using uniqueness of derivatives on the domain. -/
theorem graph_height_lipschitzOnWith_of_projection_eqOn {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {s : Set (normalHyperplane n₀)} {g : normalHyperplane n₀ → E}
    {D : normalHyperplane n₀ → normalHyperplane n₀ →L[ℝ] E}
    {n : normalHyperplane n₀ → E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x)
    (hproj : Set.EqOn (fun x => projectionToHyperplane n₀ hn₀ (g x)) id s)
    (horth : ∀ x ∈ s, ∀ v, inner ℝ (n x) (D x v) = 0)
    (hcap : ∀ x ∈ s, ‖n x - n₀‖ ≤ 1 / 4) :
    LipschitzOnWith (1 / 3 : ℝ≥0) (fun x => inner ℝ n₀ (g x)) s := by
  apply graph_height_lipschitzOnWith hn₀ hs hg _ horth hcap
  intro x hx
  have hd := (projectionToHyperplane n₀ hn₀).hasFDerivAt.comp_hasFDerivWithinAt x
    (hg x hx)
  exact hu.eq hx (hd.congr' hproj.symm hx) (hasFDerivWithinAt_id x s)

end ExtendibilityPaper.Geometry
