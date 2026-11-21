import ExtendibilityPaper.Geometry.SmoothedRoundedLensReach
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import Mathlib.Analysis.Convex.Topology

/-! # Actual curvature control, including the boundary of the convex hull

Continuity of the actual normal derivative extends its interior estimate to
the closed convex cylinder. No neighborhood derivative bound outside the
cylinder and no shape certificate is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff NNReal
namespace ExtendibilityPaper.Geometry

namespace SmoothLevel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed-convex-domain normal derivative control, obtained from the actual
interior estimate and continuity of the derivative at a regular point. -/
theorem norm_fderiv_normal_le_on_convex {f : E → ℝ} {S : Set E} {M : ℝ≥0} {m : ℝ}
    (hf : ContDiff ℝ ∞ f) (hS : Convex ℝ S) (hSi : (interior S).Nonempty)
    (hD : LipschitzOnWith M (fderiv ℝ f) S) (hm : 0<m)
    {x : E} (hx : x∈S) (hgrad : m≤‖fderiv ℝ f x‖) :
    ‖fderiv ℝ (normal f) x‖≤4*(M:ℝ)/m := by
  let U := {z : E | m/2<‖fderiv ℝ f z‖}
  have hU : IsOpen U := isOpen_lt continuous_const (hf.continuous_fderiv (by simp)).norm
  have hxU : x∈U := by dsimp [U]; linarith
  have hxcl : x∈closure (interior S) := by
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hSi]
    exact subset_closure hx
  have hxV : x∈closure (U∩interior S) := hU.inter_closure ⟨hxU,hxcl⟩
  have hncont : ContinuousAt (fun z => ‖fderiv ℝ (normal f) z‖) x :=
    ((contDiffAt_normal hf (hm.trans_le hgrad)).continuousAt_fderiv (by simp)).norm
  apply ContinuousWithinAt.closure_le hxV hncont.continuousWithinAt continuousWithinAt_const
  intro y hy
  have hnorm := norm_fderiv_normal_le (f:=f) (U:=U∩interior S) (a:=m/2)
    (by positivity) (fun z hz => hz.1.le)
    (hD.mono (fun z hz => interior_subset hz.2)) (hU.inter isOpen_interior) hy
  convert hnorm using 1
  field_simp
  ring
end SmoothLevel

variable {d : ℕ} {ρ : ℝ} (hρ : 0<ρ)
variable {f g : Ambient d → Ambient d×ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
include hfg horder

/-- Pointwise operator-norm control of the actual normalized-gradient derivative
on the literal rounded level, with no gap at the boundary of the hull. -/
theorem smoothedRoundedLens_normal_derivative_bound {η b : ℝ} (hη : 0<η)
    (hηsmall : η≤1/8) (hb : 4*η≤b) {x : WithLp 2 (Ambient d×ℝ)}
    (hx : smoothedRoundedLensFunction d ρ hρ f g hf hg η b x=0) :
    ‖fderiv ℝ (SmoothLevel.normal (smoothedRoundedLensFunction d ρ hρ f g hf hg η b)) x‖ ≤
      20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ) := by
  let S := graphLensCylinder (closedBall (smoothedSheetBase d ρ f 0) (3/2))
  have hSi : (interior S).Nonempty := by
    let U := {p : WithLp 2 (Ambient d×ℝ) | p.fst∈ball (smoothedSheetBase d ρ f 0) (3/2)}
    have hU : IsOpen U := isOpen_ball.preimage (WithLp.continuous_fst 2 (Ambient d) ℝ)
    have hUS : U⊆S := fun p hp => (show dist p.fst (smoothedSheetBase d ρ f 0)<3/2 from hp).le
    refine ⟨WithLp.toLp 2 (smoothedSheetBase d ρ f 0,0), interior_maximal hUS hU ?_⟩
    change dist (smoothedSheetBase d ρ f 0) (smoothedSheetBase d ρ f 0)<3/2
    simp
  have hnorm := SmoothLevel.norm_fderiv_normal_le_on_convex
    (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b)
    (convex_graphLensCylinder (convex_closedBall _ _)) hSi
    (smoothedRoundedLensFunction_derivative_lipschitzOn hρ hf hg hη b)
    (by norm_num : (0:ℝ)<1/5)
    (smoothedRoundedLens_level_subset_cylinder hρ hf hg hη b hx)
    (smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb x hx)
  convert hnorm using 1
  ring

/-- The same radius used for the injective normal strip controls every actual
ambient tangent derivative of the unit normal. -/
theorem smoothedRoundedLens_normal_shape_bound {η b : ℝ} (hη : 0<η)
    (hηsmall : η≤1/8) (hb : 4*η≤b) {x : WithLp 2 (Ambient d×ℝ)}
    (hx : smoothedRoundedLensFunction d ρ hρ f g hf hg η b x=0)
    (v : WithLp 2 (Ambient d×ℝ)) :
    (1/(20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)))*
      ‖fderiv ℝ (SmoothLevel.normal (smoothedRoundedLensFunction d ρ hρ f g hf hg η b)) x v‖≤‖v‖ := by
  have hbnd := smoothedRoundedLens_normal_derivative_bound hρ hf hg hfg horder hη hηsmall hb hx
  have hp := (fderiv ℝ (SmoothLevel.normal (smoothedRoundedLensFunction d ρ hρ f g hf hg η b)) x).le_opNorm v
  have hm := smoothedRoundedLensDerivativeConstant_pos d hρ hη
  have hh := hp.trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg v))
  rw [one_div,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0<20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ))).mpr
  simpa only [one_div,mul_comm,div_eq_mul_inv] using hh
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.norm_fderiv_normal_le_on_convex,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_normal_derivative_bound,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_normal_shape_bound] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
