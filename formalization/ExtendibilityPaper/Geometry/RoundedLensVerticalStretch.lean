import ExtendibilityPaper.Geometry.SmoothedRoundedLensTopology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A smooth global vertical stretch for the rounded lens

The actual monotone smooth sign cutoff is constant past half the collar
height. A nonnegative variable amplitude gives an everywhere invertible
triangular derivative and a genuine global smooth diffeomorphism.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.Geometry

/-- A fixed smooth odd nondecreasing cutoff, equal to ±1 past ±b/2. -/
def verticalStretchSign (b t : ℝ) : ℝ :=
  Real.smoothTransition (2*t/b) - Real.smoothTransition (-2*t/b)

theorem verticalStretchSign_contDiff (b : ℝ) : ContDiff ℝ ∞ (verticalStretchSign b) := by
  unfold verticalStretchSign
  fun_prop

@[simp] theorem verticalStretchSign_zero (b : ℝ) : verticalStretchSign b 0 = 0 := by
  simp [verticalStretchSign]

theorem verticalStretchSign_neg (b t : ℝ) :
    verticalStretchSign b (-t) = -verticalStretchSign b t := by
  simp only [verticalStretchSign]
  rw [show 2*(-t)/b = -2*t/b by ring, show -2*(-t)/b = 2*t/b by ring]
  ring

theorem verticalStretchSign_bounds (b t : ℝ) :
    -1 ≤ verticalStretchSign b t ∧ verticalStretchSign b t ≤ 1 := by
  have hp := Real.smoothTransition.nonneg (2*t/b)
  have hp' := Real.smoothTransition.le_one (2*t/b)
  have hn := Real.smoothTransition.nonneg (-2*t/b)
  have hn' := Real.smoothTransition.le_one (-2*t/b)
  unfold verticalStretchSign
  constructor <;> linarith

theorem verticalStretchSign_monotone {b : ℝ} (hb : 0 < b) :
    Monotone (verticalStretchSign b) := by
  intro s t hst
  have hp := Real.smoothTransition.monotone (show 2*s/b ≤ 2*t/b by gcongr)
  have hn := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (show -2*t ≤ -2*s by linarith) hb.le)
  unfold verticalStretchSign
  linarith

theorem verticalStretchSign_one {b t : ℝ} (hb : 0 < b) (ht : b/2 ≤ t) :
    verticalStretchSign b t = 1 := by
  unfold verticalStretchSign
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).mpr (by linarith)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
  ring

theorem verticalStretchSign_neg_one {b t : ℝ} (hb : 0 < b) (ht : t ≤ -b/2) :
    verticalStretchSign b t = -1 := by
  have hh := verticalStretchSign_one hb (t := -t) (by linarith)
  rw [verticalStretchSign_neg] at hh
  linarith

theorem verticalStretchSign_deriv_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ deriv (verticalStretchSign b) t :=
  (verticalStretchSign_monotone hb).deriv_nonneg

section Stretch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical base is unchanged, and the vertical coordinate is the
explicit monotone stretch, including its midpoint translation. -/
def verticalStretch (b : ℝ) (mid amplitude : E → ℝ) (p : E × ℝ) : E × ℝ :=
  (p.1, mid p.1 + p.2 + amplitude p.1 * verticalStretchSign b p.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem verticalStretch_fst (b : ℝ) (mid amplitude : E → ℝ) (p : E × ℝ) :
    (verticalStretch b mid amplitude p).1 = p.1 := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem verticalStretch_at_zero (b : ℝ) (mid amplitude : E → ℝ) (z : E) :
    verticalStretch b mid amplitude (z, 0) = (z, mid z) := by
  simp [verticalStretch]

theorem verticalStretch_contDiff (b : ℝ) {mid amplitude : E → ℝ}
    (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude) :
    ContDiff ℝ ∞ (verticalStretch b mid amplitude) := by
  exact contDiff_fst.prodMk (((hm.comp contDiff_fst).add contDiff_snd).add
    ((ha.comp contDiff_fst).mul ((verticalStretchSign_contDiff b).comp contDiff_snd)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem verticalStretch_fiber_strictMono {b : ℝ} (hb : 0 < b)
    (mid amplitude : E → ℝ) (z : E) (ha : 0 ≤ amplitude z) :
    StrictMono (fun t => (verticalStretch b mid amplitude (z,t)).2) := by
  intro s t hst
  have hh := mul_le_mul_of_nonneg_left ((verticalStretchSign_monotone hb) hst.le) ha
  change mid z+s+amplitude z*verticalStretchSign b s <
    mid z+t+amplitude z*verticalStretchSign b t
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem verticalStretch_fiber_surjective (b : ℝ) (mid amplitude : E → ℝ)
    (z : E) (ha : 0 ≤ amplitude z) :
    Function.Surjective (fun t => (verticalStretch b mid amplitude (z,t)).2) := by
  intro y
  let l := y-mid z-amplitude z
  let u := y-mid z+amplitude z
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hl : (verticalStretch b mid amplitude (z,l)).2 ≤ y := by
    have hh := mul_le_mul_of_nonneg_left (verticalStretchSign_bounds b l).2 ha
    dsimp [verticalStretch, l] at *
    linarith
  have hu : y ≤ (verticalStretch b mid amplitude (z,u)).2 := by
    have hh := mul_le_mul_of_nonneg_left (verticalStretchSign_bounds b u).1 ha
    dsimp [verticalStretch, u] at *
    linarith
  have hc : Continuous (fun t => (verticalStretch b mid amplitude (z,t)).2) := by
    change Continuous (fun t => mid z+t+amplitude z*verticalStretchSign b t)
    exact (continuous_const.add continuous_id).add
      (continuous_const.mul (verticalStretchSign_contDiff b).continuous)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hlu hc.continuousOn ⟨hl, hu⟩
  exact ⟨t, ht⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem verticalStretch_bijective {b : ℝ} (hb : 0 < b) (mid amplitude : E → ℝ)
    (ha : ∀ z, 0 ≤ amplitude z) : Function.Bijective (verticalStretch b mid amplitude) := by
  constructor
  · rintro ⟨x,s⟩ ⟨y,t⟩ hst
    have hxy := congrArg Prod.fst hst
    change x=y at hxy
    subst y
    have hv := (verticalStretch_fiber_strictMono hb mid amplitude x (ha x)).injective
      (congrArg Prod.snd hst)
    subst t
    rfl
  · rintro ⟨z,y⟩
    obtain ⟨t, ht⟩ := verticalStretch_fiber_surjective b mid amplitude z (ha z) y
    exact ⟨(z,t), Prod.ext rfl ht⟩

theorem verticalStretch_fderiv_fst (b : ℝ) {mid amplitude : E → ℝ}
    (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude) (p v : E × ℝ) :
    (fderiv ℝ (verticalStretch b mid amplitude) p v).1 = v.1 := by
  have hh := ((hasFDerivAt_fst (p := verticalStretch b mid amplitude p)).comp p
    ((verticalStretch_contDiff b hm ha).differentiable (by simp) p).hasFDerivAt).fderiv
  have he : Prod.fst ∘ verticalStretch b mid amplitude = Prod.fst := rfl
  rw [he, fderiv_fst] at hh
  exact (congrArg (fun D : (E × ℝ) →L[ℝ] E => D v) hh).symm

theorem verticalStretch_fderiv_vertical (b : ℝ) {mid amplitude : E → ℝ}
    (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude) (p : E × ℝ) :
    fderiv ℝ (verticalStretch b mid amplitude) p (0,1) =
      (0, 1+amplitude p.1*deriv (verticalStretchSign b) p.2) := by
  have hcurve : HasDerivAt (fun t => verticalStretch b mid amplitude (p.1,t))
      (0, 1+amplitude p.1*deriv (verticalStretchSign b) p.2) p.2 := by
    simpa only [verticalStretch, zero_add, Pi.add_apply, id_eq] using (hasDerivAt_const p.2 p.1).prodMk
      (((hasDerivAt_const p.2 (mid p.1)).add (hasDerivAt_id p.2)).add
        (((verticalStretchSign_contDiff b).differentiable (by simp) p.2).hasDerivAt.const_mul
          (amplitude p.1)))
  have hcomp := ((verticalStretch_contDiff b hm ha).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
    p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact hcomp.unique hcurve

private theorem triangular_bijective (D : (E × ℝ) →L[ℝ] (E × ℝ))
    (hfst : ∀ v, (D v).1 = v.1) {c : ℝ} (hc : c ≠ 0)
    (hv : D (0,1) = (0,c)) : Function.Bijective D := by
  have he (z : E) (t : ℝ) : D (z,t) = (z, (D (z,0)).2+c*t) := by
    have hzt : (z,t) = (z,0) + t • ((0:E), (1:ℝ)) := by ext <;> simp
    rw [hzt, map_add, map_smul, hv]
    ext <;> simp [hfst, mul_comm]
  constructor
  · rintro ⟨x,s⟩ ⟨y,t⟩ h
    have hxy := congrArg Prod.fst h
    rw [hfst, hfst] at hxy
    dsimp only at hxy
    subst y
    rw [he x s, he x t] at h
    have hh := congrArg Prod.snd h
    dsimp only at hh
    have ht : s=t := (mul_left_cancel₀ hc) (by linarith : c*s=c*t)
    subst t
    rfl
  · rintro ⟨z,y⟩
    refine ⟨(z, (y-(D (z,0)).2)/c), ?_⟩
    rw [he]
    refine Prod.ext rfl ?_
    dsimp only
    field_simp
    ring

theorem verticalStretch_fderiv_bijective {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) (p : E × ℝ) :
    Function.Bijective (fderiv ℝ (verticalStretch b mid amplitude) p) := by
  apply triangular_bijective _ (verticalStretch_fderiv_fst b hm ha p)
    (show 1+amplitude p.1*deriv (verticalStretchSign b) p.2 ≠ 0 from
      ne_of_gt (by positivity [verticalStretchSign_deriv_nonneg hb p.2, hamp p.1]))
    (verticalStretch_fderiv_vertical b hm ha p)

variable [CompleteSpace E]

def verticalStretchDerivativeEquiv {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) (p : E × ℝ) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (LinearEquiv.ofBijective (fderiv ℝ (verticalStretch b mid amplitude) p).toLinearMap
    (verticalStretch_fderiv_bijective hb hm ha hamp p)).toContinuousLinearEquivOfContinuous
      (fderiv ℝ (verticalStretch b mid amplitude) p).continuous

def verticalStretchHomeomorph {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) : (E × ℝ) ≃ₜ (E × ℝ) :=
  (Equiv.ofBijective (verticalStretch b mid amplitude)
    (verticalStretch_bijective hb mid amplitude hamp)).toHomeomorphOfContinuousOpen
    (verticalStretch_contDiff b hm ha).continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (f' := verticalStretchDerivativeEquiv hb hm ha hamp)
      (fun p => (verticalStretch_contDiff b hm ha).contDiffAt.hasStrictFDerivAt'
        ((verticalStretch_contDiff b hm ha).differentiable (by simp) p).hasFDerivAt (by simp)))

theorem verticalStretchHomeomorph_contDiff_symm {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) :
    ContDiff ℝ ∞ (verticalStretchHomeomorph hb hm ha hamp).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := verticalStretchHomeomorph hb hm ha hamp
  let D := verticalStretchDerivativeEquiv hb hm ha hamp (e.symm y)
  apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (by trivial)
  · exact ((verticalStretch_contDiff b hm ha).differentiable (by simp) (e.symm y)).hasFDerivAt
  · exact (verticalStretch_contDiff b hm ha).contDiffAt

/-- The constructed global map and its actual inverse are both C∞. -/
def verticalStretchDiffeomorph {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) :
    Diffeomorph 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × ℝ) (E × ℝ) (E × ℝ) ∞ where
  toEquiv := (verticalStretchHomeomorph hb hm ha hamp).toEquiv
  contMDiff_toFun := (verticalStretch_contDiff b hm ha).contMDiff
  contMDiff_invFun := (verticalStretchHomeomorph_contDiff_symm hb hm ha hamp).contMDiff

@[simp] theorem verticalStretchDiffeomorph_apply {b : ℝ} (hb : 0 < b)
    {mid amplitude : E → ℝ} (hm : ContDiff ℝ ∞ mid) (ha : ContDiff ℝ ∞ amplitude)
    (hamp : ∀ z, 0 ≤ amplitude z) (p : E × ℝ) :
    verticalStretchDiffeomorph hb hm ha hamp p = verticalStretch b mid amplitude p := rfl

end Stretch
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.verticalStretchSign_contDiff,
      ``ExtendibilityPaper.Geometry.verticalStretchSign_monotone,
      ``ExtendibilityPaper.Geometry.verticalStretchSign_one,
      ``ExtendibilityPaper.Geometry.verticalStretchSign_neg_one,
      ``ExtendibilityPaper.Geometry.verticalStretch_bijective,
      ``ExtendibilityPaper.Geometry.verticalStretch_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.verticalStretchHomeomorph,
      ``ExtendibilityPaper.Geometry.verticalStretchHomeomorph_contDiff_symm,
      ``ExtendibilityPaper.Geometry.verticalStretchDiffeomorph,
      ``ExtendibilityPaper.Geometry.verticalStretchDiffeomorph_apply] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
