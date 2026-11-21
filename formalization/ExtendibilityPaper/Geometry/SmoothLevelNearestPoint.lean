import ExtendibilityPaper.Geometry.SmoothLevelGraph
import ExtendibilityPaper.Geometry.NormalTubeMetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Nearest points on actual regular scalar levels lie along the normal

The local smooth level graph is constructed by the implicit-function theorem.
The literal distance-minimizing inequality gives a local minimum in those
graph coordinates. Fermat's theorem then makes the displacement orthogonal
to the whole normal hyperplane, and hence a multiple of the actual normalized
gradient. No nearest-point normality certificate or level manifold is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A genuine nearest point on a regular scalar level has displacement
orthogonal to every vector in its normal hyperplane. -/
theorem level_minimizer_displacement_orthogonal {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {x z : E} {a : ℝ}
    (hxreg : 0 < ‖fderiv ℝ f x‖) (hx : f x = a)
    (hmin : ∀ y, f y = a → dist z x ≤ dist z y)
    (v : normalHyperplane (normal f x)) :
    ⟪z - x, (v : E)⟫_ℝ = 0 := by
  obtain ⟨ψ, hψ0, _hψsmooth, hψD, hgraph⟩ := exists_local_smooth_level_graph hf hxreg
  let g : normalHyperplane (normal f x) → E := fun u => x + (u : E) + ψ u • normal f x
  have hg0 : g 0 = x := by simp only [g, Submodule.coe_zero, add_zero, hψ0, zero_smul]
  have hgD : HasFDerivAt g (normalHyperplane (normal f x)).subtypeL 0 := by
    have hd := ((normalHyperplane (normal f x)).subtypeL.hasFDerivAt.const_add x).add
      (hψD.smul_const (normal f x))
    simp only [ContinuousLinearMap.zero_smulRight, add_zero] at hd
    convert hd using 1
    ext u
    rfl
  have hparam : Tendsto (fun u : normalHyperplane (normal f x) => (u, ψ u)) (𝓝 0) (𝓝 (0 : normalHyperplane (normal f x) × ℝ)) := by
    have hp : Tendsto (fun u : normalHyperplane (normal f x) => (u, ψ u)) (𝓝 0) (𝓝 ((0 : normalHyperplane (normal f x)), ψ 0)) :=
      continuousAt_id.prodMk hψD.continuousAt
    simpa only [hψ0, Prod.mk_zero_zero] using hp
  have hgLevel : ∀ᶠ u in 𝓝 (0 : normalHyperplane (normal f x)), f (g u) = a := by
    filter_upwards [hparam hgraph] with u hu
    exact (hu.mpr rfl).trans hx
  have hm : IsLocalMin (fun u : normalHyperplane (normal f x) => ‖z - g u‖ ^ 2) 0 := by
    filter_upwards [hgLevel] with u hu
    rw [hg0]
    simpa only [dist_eq_norm] using
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmin (g u) hu)
  have hq := (hasStrictFDerivAt_norm_sq (z - g 0)).hasFDerivAt.comp 0
    ((hasFDerivAt_const z (0 : normalHyperplane (normal f x))).sub hgD)
  have he := hq.fderiv.symm.trans hm.fderiv_eq_zero
  have hv := congrArg (fun D : normalHyperplane (normal f x) →L[ℝ] ℝ => D v) he
  simp only [hg0, ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
    two_smul, add_apply, innerSL_apply_apply, inner_neg_right, zero_apply,
    Submodule.subtypeL_apply] at hv
  linarith

/-- Normality and the exact signed normal distance are derived from the
actual minimizing inequality on the literal level set. -/
theorem normal_direction_of_level_minimizer {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {x z : E} {a : ℝ}
    (hxreg : 0 < ‖fderiv ℝ f x‖) (hx : f x = a)
    (hmin : ∀ y, f y = a → dist z x ≤ dist z y) :
    ∃ t : ℝ, z = x + t • normal f x ∧ |t| = dist z x := by
  have ho : z - x ∈ (normalHyperplane (normal f x))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact level_minimizer_displacement_orthogonal hf hxreg hx hmin ⟨v, hv⟩
  have hspan : z - x ∈ ℝ ∙ normal f x := by
    simpa only [normalHyperplane, Submodule.orthogonal_orthogonal] using ho
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
  refine ⟨t, ?_, ?_⟩
  · exact (sub_eq_iff_eq_add.mp ht.symm).trans (add_comm _ _)
  · rw [dist_eq_norm, ← ht, norm_smul, norm_normal f hxreg, mul_one, Real.norm_eq_abs]

/-- Subtype form for the generic metric normal-tube theorems. The only
normality input they require is supplied by this proved analytic result. -/
theorem normal_direction_of_isNearest_level {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (z : E) (x : {y : E // f y = a})
    (hxreg : 0 < ‖fderiv ℝ f x.val‖)
    (hmin : NormalTube.IsNearest (Subtype.val : {y : E // f y = a} → E) z x) :
    ∃ t : ℝ, z = x.val + t • normal f x.val ∧ |t| = dist z x.val := by
  apply normal_direction_of_level_minimizer hf hxreg x.property
  intro y hy
  exact hmin ⟨y, hy⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``level_minimizer_displacement_orthogonal,
      ``normal_direction_of_level_minimizer,
      ``normal_direction_of_isNearest_level] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothLevel
