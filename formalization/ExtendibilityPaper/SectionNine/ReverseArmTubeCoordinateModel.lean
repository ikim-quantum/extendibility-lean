import ExtendibilityPaper.SectionNine.ReverseArmSourceCutCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A cylinder coordinate on the whole tube between the two rounded cuts

The model is `Y × ℝ` with the unit body `‖z‖² + h² ≤ 1`, the cut body
below the height `-c` and its mirror image above the height `c`. The tube
region is the unit body off both.

A point `(z,h)` gets the direction `y = z / g(h)`, where the width profile
`g` is `1 + h` below the height `-κ` and `1 - h` above `κ`. So `y` is the
stereographic direction from the south pole near the lower cut and from the
north pole near the upper cut. In the coordinates `(y,h)` the level sets of
`y` are vertical lines.

With `A = (1 + ‖y‖²)/2` and the exit time `a` of the cut body, the south
fibre parameter is `A (1+h)` and the collar parameter of the lower face is
`s = a y - A (1+h)`. The collar parameter of the upper face, taken through
the mirror image with the same exit time, is `s = a y - A (1-h)`. The two
prescribed axial coordinates `-1 - s` and `1 + s` are both affine in the
height with the same slope `A`:

`-1 - s = A h - (1 + a y - A)`,  `1 + s = A h + (1 + a y - A)`.

The axial coordinate is `u = A h + ψ(h) (1 + a y - A)` for a monotone step
`ψ` from `-1` to `1`. The offset `1 + a y - A` is positive, so `u` is
strictly increasing along every vertical line, with derivative at least
`A`. The cylinder coordinate is `(u, y / r)`, where `r` is the stereographic
radius of the rims.

The map is smooth on an open set containing the closed tube region, its
derivative is injective there, and it is injective. On the tube region the
axial coordinate lies strictly between `-1` and `1` and the transverse
coordinate in the closed unit ball. Below the height `-κ` the map inverts
the lower collar after the substitution `s = -u - 1`, and above `κ` it
inverts the mirrored collar after `s = u - 1`. On the cut body it is at
most `-1` and on the mirrored cut body at least `1`. No fullness of the
image is claimed: near the rims the tube is a cusp between the face and the
unit sphere, and the wall of the image is where `‖y‖² g(h)² = 1 - h²`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmTube
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut

section General
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- A map with a differentiable local left inverse has injective
derivative. -/
theorem injective_fderiv_of_leftInverse {f : X → Z} {k : Z → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k (f x))
    (inv : ∀ᶠ z in 𝓝 x, k (f z) = z) : Injective (fderiv ℝ f x) := by
  have comp : fderiv ℝ (k ∘ f) x = (fderiv ℝ k (f x)).comp (fderiv ℝ f x) := fderiv_comp x hk hf
  have ident : fderiv ℝ (k ∘ f) x = ContinuousLinearMap.id ℝ X := by
    have eq : (k ∘ f) =ᶠ[𝓝 x] id := inv
    rw [eq.fderiv_eq]
    exact fderiv_id
  intro v w h
  have h2 := congrArg (fderiv ℝ k (f x)) h
  have e1 : (fderiv ℝ k (f x)) (fderiv ℝ f x v) = v := by
    have := congrArg (fun T : X →L[ℝ] X => T v) (comp.symm.trans ident)
    exact this
  have e2 : (fderiv ℝ k (f x)) (fderiv ℝ f x w) = w := by
    have := congrArg (fun T : X →L[ℝ] X => T w) (comp.symm.trans ident)
    exact this
  rw [e1, e2] at h2
  exact h2

end General

section Exit
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The directions on which the exit time is used: squared stereographic
radius less than three. -/
abbrev exitDirections : Set Y := capDirections (Y := Y) (1 / 2)

theorem mem_exitDirections {y : Y} : y ∈ exitDirections (Y := Y) ↔ ‖y‖ ^ 2 < 3 := by
  change ‖y‖ ^ 2 < (1 + 1 / 2) / (1 - 1 / 2) ↔ _
  norm_num

/-- The exit time of the cut body along the rays from the south pole. -/
structure CutExit (c η : ℝ) (a : Y → ℝ) : Prop where
  range : ∀ y ∈ exitDirections (Y := Y), a y ∈ Ioc ((1 - (c + η)) / 4) 1
  smooth : ∀ y ∈ exitDirections (Y := Y), ContDiffAt ℝ ∞ a y
  cut : ∀ y ∈ exitDirections (Y := Y), ∀ τ ∈ Ioo ((1 - (c + η)) / 4) 2,
    (polarMap ((y,τ) : Y × ℝ) ∈ cutBody c η ↔ τ ≤ a y)
  rim : ∀ y ∈ exitDirections (Y := Y), (a y < 1 ↔ ‖y‖ ^ 2 < (1 + (c + η)) / (1 - (c + η)))

theorem exists_cutExit [FiniteDimensional ℝ Y] {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hθ : c + η ≤ 1 / 8) : ∃ a : Y → ℝ, CutExit c η a := by
  obtain ⟨a,ra,sa,cut,rim⟩ := exists_cut_exit (Y := Y) (ε := 1 / 2) hc hη hθ
  exact ⟨a,ra,sa,cut,rim⟩

variable {c η : ℝ} {a : Y → ℝ}

/-- The face of the cut body lies below the height `-c`. -/
theorem CutExit.face_height (E : CutExit c η a) (hη : 0 < η) (hc1 : c ≤ 1)
    {y : Y} (hy : y ∈ exitDirections (Y := Y)) : a y ≤ (1 + ‖y‖ ^ 2) / 2 * (1 - c) := by
  have ra := E.range y hy
  have mem : polarMap ((y,a y) : Y × ℝ) ∈ cutBody c η :=
    (E.cut y hy (a y) ⟨ra.1,lt_of_le_of_lt ra.2 (by norm_num)⟩).mpr le_rfl
  have height := cutBody_height hη hc1 mem
  have hd := polarScale_denominator_pos y
  have eq : (polarMap ((y,a y) : Y × ℝ)).2 = 2 * a y / (1 + ‖y‖ ^ 2) - 1 := rfl
  rw [eq] at height
  have h2 : 2 * a y / (1 + ‖y‖ ^ 2) ≤ 1 - c := by linarith
  rw [div_le_iff₀ hd] at h2
  linarith

/-- The offset of the two collar normal forms is positive. -/
theorem CutExit.offset_pos (E : CutExit c η a) (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8)
    {y : Y} (hy : y ∈ exitDirections (Y := Y)) : 0 < 1 + a y - (1 + ‖y‖ ^ 2) / 2 := by
  have ra := E.range y hy
  have y3 : ‖y‖ ^ 2 < 3 := mem_exitDirections.mp hy
  by_cases inside : ‖y‖ ^ 2 < (1 + (c + η)) / (1 - (c + η))
  · have bound : (1 + (c + η)) / (1 - (c + η)) ≤ 9 / 7 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith [ra.1]
  · have one : a y = 1 := by
      apply le_antisymm ra.2
      by_contra h
      exact inside ((E.rim y hy).mp (not_le.mp h))
    rw [one]
    linarith

end Exit

/-- The width profile and the axial step of a tube coordinate. Below the
height `-κ` the width is `1 + h` and the step is `-1`; above `κ` the width
is `1 - h` and the step is `1`. The width keeps the unit sphere inside the
cylinder of stereographic radius `r`, `r² = (1+c+η)/(1-c-η)`. -/
structure TubeProfile (c η : ℝ) where
  κ : ℝ
  κ_pos : 0 < κ
  κ_lt : κ < c
  g : ℝ → ℝ
  ψ : ℝ → ℝ
  smooth_g : ∀ h : ℝ, |h| < 1 / 2 → ContDiffAt ℝ ∞ g h
  pos_g : ∀ h : ℝ, |h| < 1 / 2 → 0 < g h
  g_low : ∀ h : ℝ, h ≤ -κ → g h = 1 + h
  g_high : ∀ h : ℝ, κ ≤ h → g h = 1 - h
  wall : ∀ h : ℝ, |h| ≤ c + η → (1 - h ^ 2) * (1 - (c + η)) ≤ (1 + (c + η)) * g h ^ 2
  smooth_ψ : ContDiff ℝ ∞ ψ
  mono_ψ : Monotone ψ
  ψ_low : ∀ h : ℝ, h ≤ -κ → ψ h = -1
  ψ_high : ∀ h : ℝ, κ ≤ h → ψ h = 1

namespace TubeProfile
variable {c η : ℝ} (pf : TubeProfile c η)

theorem neg_one_le_ψ (h : ℝ) : -1 ≤ pf.ψ h := by
  rcases le_total h (-pf.κ) with l | l
  · rw [pf.ψ_low h l]
  · have := pf.mono_ψ l
    rw [pf.ψ_low _ le_rfl] at this
    exact this

theorem ψ_le_one (h : ℝ) : pf.ψ h ≤ 1 := by
  rcases le_total pf.κ h with l | l
  · rw [pf.ψ_high h l]
  · have := pf.mono_ψ l
    rw [pf.ψ_high _ le_rfl] at this
    exact this

end TubeProfile

/-- A profile with the smooth absolute value as width defect. Its wall lies
strictly inside the cylinder in the middle. -/
def simpleProfile {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) : TubeProfile c η where
  κ := c / 2
  κ_pos := by positivity
  κ_lt := by linarith
  g := fun h => 1 - smoothAbs (c / 2) h
  ψ := fun h => 2 * Real.smoothTransition ((h + c / 2) / c) - 1
  smooth_g := fun h _ => (contDiff_const.sub (smoothAbs_contDiff (c / 2))).contDiffAt
  pos_g := fun h hh => by
    have := smoothAbs_le_abs_add (show (0 : ℝ) < c / 2 by positivity) h
    change 0 < 1 - smoothAbs (c / 2) h
    linarith
  g_low := fun h hh => by
    have habs : c / 2 ≤ |h| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    change 1 - smoothAbs (c / 2) h = 1 + h
    rw [smoothAbs_eq_abs (by positivity) habs, abs_of_nonpos (by linarith)]
    ring
  g_high := fun h hh => by
    have habs : c / 2 ≤ |h| := by
      rw [abs_of_nonneg (by linarith)]
      exact hh
    change 1 - smoothAbs (c / 2) h = 1 - h
    rw [smoothAbs_eq_abs (by positivity) habs, abs_of_nonneg (by linarith)]
  wall := fun h hh => by
    have abs0 := abs_nonneg h
    have hsq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
    by_cases big : c / 2 ≤ |h|
    · rw [smoothAbs_eq_abs (by positivity) big, hsq]
      have h1 : 0 ≤ 1 - |h| := by linarith
      have key : (1 + |h|) * (1 - (c + η)) ≤ (1 + (c + η)) * (1 - |h|) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right key h1]
    · have small : |h| ≤ c / 2 := (not_le.mp big).le
      have le := ReverseCompletedArm.smoothAbs_le_of_abs_le (show (0 : ℝ) < c / 2 by positivity) small
      have ge := abs_le_smoothAbs (show (0 : ℝ) < c / 2 by positivity) h
      have g0 : 1 - c / 2 ≤ 1 - smoothAbs (c / 2) h := by linarith
      have g1 : 0 ≤ 1 - c / 2 := by linarith
      have sq : (1 - c / 2) ^ 2 ≤ (1 - smoothAbs (c / 2) h) ^ 2 := pow_le_pow_left₀ g1 g0 2
      have base : 1 - (c + η) ≤ (1 + (c + η)) * (1 - c / 2) ^ 2 := by nlinarith
      have hsq0 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith [mul_le_mul_of_nonneg_left sq (show (0 : ℝ) ≤ 1 + (c + η) by linarith)]
  smooth_ψ := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const c))).sub contDiff_const
  mono_ψ := fun x y hxy => by
    have h := Real.smoothTransition.monotone
      (show (x + c / 2) / c ≤ (y + c / 2) / c from
        div_le_div_of_nonneg_right (by linarith) hc.le)
    change 2 * Real.smoothTransition ((x + c / 2) / c) - 1 ≤
      2 * Real.smoothTransition ((y + c / 2) / c) - 1
    linarith
  ψ_low := fun h hh => by
    have nonpos : (h + c / 2) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    change 2 * Real.smoothTransition ((h + c / 2) / c) - 1 = -1
    rw [Real.smoothTransition.zero_of_nonpos nonpos]
    ring
  ψ_high := fun h hh => by
    have ge : 1 ≤ (h + c / 2) / c := by
      rw [le_div_iff₀ hc]
      linarith
    change 2 * Real.smoothTransition ((h + c / 2) / c) - 1 = 1
    rw [Real.smoothTransition.one_of_one_le ge]
    ring

section Map
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {c η : ℝ} (pf : TubeProfile c η) (r : ℝ) (a : Y → ℝ)

/-- The direction of a point: its horizontal part divided by the width. -/
def tubeDirection (q : Y × ℝ) : Y := (pf.g q.2)⁻¹ • q.1

/-- The axial coordinate in terms of the direction and the height. -/
def axialFun (ψ : ℝ → ℝ) (p : Y × ℝ) : ℝ :=
  (1 + ‖p.1‖ ^ 2) / 2 * p.2 + ψ p.2 * (1 + a p.1 - (1 + ‖p.1‖ ^ 2) / 2)

/-- The straightening `(z,h) ↦ (y,h)`. -/
def straighten (q : Y × ℝ) : Y × ℝ := (tubeDirection pf q,q.2)

/-- The cylinder coordinate of the tube. -/
def tubeMap (q : Y × ℝ) : ℝ × Y :=
  (axialFun a pf.ψ (straighten pf q),r⁻¹ • tubeDirection pf q)

/-- The open set on which the cylinder coordinate is used. -/
def tubeDomain : Set (Y × ℝ) := {q | |q.2| < 1 / 2 ∧ tubeDirection pf q ∈ exitDirections (Y := Y)}

/-- The tube region: the unit body off the cut body and off its mirror
image. -/
def tubeRegion (c η : ℝ) : Set (Y × ℝ) :=
  {q | q ∈ unitBody ∧ q ∉ cutBody c η ∧ ((q.1,-q.2) : Y × ℝ) ∉ cutBody c η}

theorem tubeMap_fst (q : Y × ℝ) :
    (tubeMap pf r a q).1 = (1 + ‖tubeDirection pf q‖ ^ 2) / 2 * q.2 +
      pf.ψ q.2 * (1 + a (tubeDirection pf q) - (1 + ‖tubeDirection pf q‖ ^ 2) / 2) := rfl

theorem tubeMap_snd (q : Y × ℝ) : (tubeMap pf r a q).2 = r⁻¹ • tubeDirection pf q := rfl

theorem contDiffAt_straighten {q : Y × ℝ} (hq : |q.2| < 1 / 2) :
    ContDiffAt ℝ ∞ (straighten pf) q := by
  have hg : ContDiffAt ℝ ∞ (fun q : Y × ℝ => pf.g q.2) q :=
    ContDiffAt.comp (f := fun q : Y × ℝ => q.2) q (pf.smooth_g q.2 hq) contDiffAt_snd
  exact ((hg.inv (pf.pos_g q.2 hq).ne').smul contDiffAt_fst).prodMk contDiffAt_snd

theorem isOpen_tubeDomain : IsOpen (tubeDomain (Y := Y) pf) := by
  have slab : IsOpen {q : Y × ℝ | |q.2| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have cont : ContinuousOn (fun q : Y × ℝ => tubeDirection pf q) {q : Y × ℝ | |q.2| < 1 / 2} := by
    intro q hq
    have h := (contDiffAt_straighten pf hq).continuousAt
    exact (continuous_fst.continuousAt.comp h).continuousWithinAt
  exact cont.isOpen_inter_preimage slab (isOpen_capDirections (1 / 2))

theorem contDiffAt_axialFun (sa : ∀ y ∈ exitDirections (Y := Y), ContDiffAt ℝ ∞ a y)
    {p : Y × ℝ} (hp : p.1 ∈ exitDirections (Y := Y)) : ContDiffAt ℝ ∞ (axialFun a pf.ψ) p := by
  have nsq : ContDiffAt ℝ ∞ (fun p : Y × ℝ => (1 + ‖p.1‖ ^ 2) / 2) p :=
    ((contDiff_const.add (contDiff_fst.norm_sq ℝ)).div_const 2).contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun p : Y × ℝ => a p.1) p :=
    ContDiffAt.comp (f := fun p : Y × ℝ => p.1) p (sa p.1 hp) contDiffAt_fst
  have hψ : ContDiffAt ℝ ∞ (fun p : Y × ℝ => pf.ψ p.2) p :=
    (pf.smooth_ψ.comp contDiff_snd).contDiffAt
  exact (nsq.mul contDiffAt_snd).add (hψ.mul ((contDiffAt_const.add ha).sub nsq))

/-- The cylinder coordinate is smooth on its domain. -/
theorem contDiffAt_tubeMap (sa : ∀ y ∈ exitDirections (Y := Y), ContDiffAt ℝ ∞ a y)
    {q : Y × ℝ} (hq : q ∈ tubeDomain pf) : ContDiffAt ℝ ∞ (tubeMap pf r a) q := by
  have hs := contDiffAt_straighten pf hq.1
  have hax : ContDiffAt ℝ ∞ (axialFun a pf.ψ) (straighten pf q) :=
    contDiffAt_axialFun pf a sa (p := straighten pf q) hq.2
  have h1 : ContDiffAt ℝ ∞ (fun q : Y × ℝ => axialFun a pf.ψ (straighten pf q)) q :=
    ContDiffAt.comp (f := straighten pf) q hax hs
  have h2 : ContDiffAt ℝ ∞ (fun q : Y × ℝ => r⁻¹ • tubeDirection pf q) q :=
    (contDiffAt_fst.comp q hs).const_smul r⁻¹
  exact h1.prodMk h2

/-- The derivative of the axial coordinate along the height is positive. -/
theorem axialFun_height_derivative (y : Y) (h : ℝ) (offset : 0 ≤ 1 + a y - (1 + ‖y‖ ^ 2) / 2) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun s : ℝ => axialFun a pf.ψ ((y,s) : Y × ℝ)) D h := by
  have hd : (0 : ℝ) < (1 + ‖y‖ ^ 2) / 2 := by positivity
  have dψ : HasDerivAt pf.ψ (deriv pf.ψ h) h :=
    (pf.smooth_ψ.differentiable (by simp) h).hasDerivAt
  have nonneg : 0 ≤ deriv pf.ψ h := pf.mono_ψ.deriv_nonneg
  refine ⟨(1 + ‖y‖ ^ 2) / 2 * 1 + deriv pf.ψ h * (1 + a y - (1 + ‖y‖ ^ 2) / 2),?_,?_⟩
  · have := mul_nonneg nonneg offset
    linarith
  · exact ((hasDerivAt_id h).const_mul ((1 + ‖y‖ ^ 2) / 2)).add
      (dψ.mul_const (1 + a y - (1 + ‖y‖ ^ 2) / 2))

end Map

section Regular
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {c η : ℝ} (pf : TubeProfile c η) (r : ℝ) (a : Y → ℝ)

/-- The derivative of the cylinder coordinate is injective on its
domain. -/
theorem injective_fderiv_tubeMap (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (E : CutExit c η a) {q : Y × ℝ} (hq : q ∈ tubeDomain pf) :
    Injective (fderiv ℝ (tubeMap pf r a) q) := by
  have hs := contDiffAt_straighten pf hq.1
  have slab : IsOpen {q : Y × ℝ | |q.2| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  -- the straightening has a differentiable left inverse
  have injS : Injective (fderiv ℝ (straighten pf) q) := by
    apply injective_fderiv_of_leftInverse (k := fun p : Y × ℝ => (pf.g p.2 • p.1,p.2))
      (hs.differentiableAt (by simp))
    · have hg : DifferentiableAt ℝ (fun p : Y × ℝ => pf.g p.2) (straighten pf q) :=
        DifferentiableAt.comp (f := fun p : Y × ℝ => p.2) (straighten pf q)
          ((pf.smooth_g q.2 hq.1).differentiableAt (by simp)) differentiableAt_snd
      exact (hg.smul differentiableAt_fst).prodMk differentiableAt_snd
    · filter_upwards [slab.mem_nhds hq.1] with z hz
      apply Prod.ext
      · change pf.g z.2 • ((pf.g z.2)⁻¹ • z.1) = z.1
        rw [smul_smul, mul_inv_cancel₀ (pf.pos_g z.2 hz).ne', one_smul]
      · rfl
  -- the second map is triangular
  let Φ : Y × ℝ → ℝ × Y := fun p => (axialFun a pf.ψ p,r⁻¹ • p.1)
  have hax : ContDiffAt ℝ ∞ (axialFun a pf.ψ) (straighten pf q) :=
    contDiffAt_axialFun pf a E.smooth (p := straighten pf q) hq.2
  have dax : DifferentiableAt ℝ (axialFun a pf.ψ) (straighten pf q) :=
    hax.differentiableAt (by simp)
  have dsnd : HasFDerivAt (fun p : Y × ℝ => r⁻¹ • p.1)
      (r⁻¹ • ContinuousLinearMap.fst ℝ Y ℝ) (straighten pf q) :=
    (hasFDerivAt_fst (p := straighten pf q)).const_smul r⁻¹
  have dΦ : HasFDerivAt Φ ((fderiv ℝ (axialFun a pf.ψ) (straighten pf q)).prod
      (r⁻¹ • ContinuousLinearMap.fst ℝ Y ℝ)) (straighten pf q) :=
    dax.hasFDerivAt.prodMk dsnd
  have injΦ : Injective (fderiv ℝ Φ (straighten pf q)) := by
    rw [dΦ.fderiv]
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,k⟩ zero
    have z1 : fderiv ℝ (axialFun a pf.ψ) (straighten pf q) (v,k) = 0 := congrArg Prod.fst zero
    have z2 : r⁻¹ • v = 0 := congrArg Prod.snd zero
    have v0 : v = 0 := by
      rcases smul_eq_zero.mp z2 with h | h
      · exact absurd h (inv_pos.mpr hr).ne'
      · exact h
    subst v0
    obtain ⟨D,Dpos,hD⟩ := axialFun_height_derivative pf a (tubeDirection pf q) q.2
      (E.offset_pos hc hη hθ hq.2).le
    have line : HasDerivAt (fun s : ℝ => ((tubeDirection pf q,s) : Y × ℝ)) ((0,1) : Y × ℝ) q.2 :=
      (hasDerivAt_const q.2 (tubeDirection pf q)).prodMk (hasDerivAt_id q.2)
    have comp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((tubeDirection pf q,s) : Y × ℝ))
      q.2 (show HasFDerivAt (axialFun a pf.ψ) (fderiv ℝ (axialFun a pf.ψ) (straighten pf q))
        ((tubeDirection pf q,q.2) : Y × ℝ) from dax.hasFDerivAt) line
    have eqD : fderiv ℝ (axialFun a pf.ψ) (straighten pf q) ((0,1) : Y × ℝ) = D := comp.unique hD
    have lin : fderiv ℝ (axialFun a pf.ψ) (straighten pf q) ((0,k) : Y × ℝ) = k * D := by
      have : ((0,k) : Y × ℝ) = k • ((0,1) : Y × ℝ) := by
        apply Prod.ext
        · simp
        · simp
      rw [this, map_smul, eqD, smul_eq_mul]
    rw [lin] at z1
    have k0 : k = 0 := by
      rcases mul_eq_zero.mp z1 with h | h
      · exact h
      · exact absurd h Dpos.ne'
    rw [k0]
    rfl
  have dΦ' : DifferentiableAt ℝ Φ (straighten pf q) := dΦ.differentiableAt
  have comp : fderiv ℝ (Φ ∘ straighten pf) q =
      (fderiv ℝ Φ (straighten pf q)).comp (fderiv ℝ (straighten pf) q) :=
    fderiv_comp q dΦ' (hs.differentiableAt (by simp))
  have eq : tubeMap pf r a = Φ ∘ straighten pf := rfl
  rw [eq, comp]
  exact injΦ.comp injS

/-- The cylinder coordinate is injective on its domain. -/
theorem injOn_tubeMap (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (E : CutExit c η a) : InjOn (tubeMap pf r a) (tubeDomain pf) := by
  intro q hq q' hq' eq
  have e1 : (tubeMap pf r a q).1 = (tubeMap pf r a q').1 := congrArg Prod.fst eq
  have e2 : r⁻¹ • tubeDirection pf q = r⁻¹ • tubeDirection pf q' := congrArg Prod.snd eq
  have dir : tubeDirection pf q = tubeDirection pf q' := by
    have := congrArg (fun v : Y => r • v) e2
    simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using this
  rw [tubeMap_fst, tubeMap_fst, ← dir] at e1
  have offset := E.offset_pos hc hη hθ hq.2
  have hA : (0 : ℝ) < (1 + ‖tubeDirection pf q‖ ^ 2) / 2 := by positivity
  have height : q.2 = q'.2 := by
    rcases lt_trichotomy q.2 q'.2 with lt | eq' | gt
    · have m := pf.mono_ψ lt.le
      have := mul_le_mul_of_nonneg_right m offset.le
      nlinarith
    · exact eq'
    · have m := pf.mono_ψ gt.le
      have := mul_le_mul_of_nonneg_right m offset.le
      nlinarith
  apply Prod.ext _ height
  have gpos := pf.pos_g q.2 hq.1
  have d1 : q.1 = pf.g q.2 • tubeDirection pf q := by
    change q.1 = pf.g q.2 • ((pf.g q.2)⁻¹ • q.1)
    rw [smul_smul, mul_inv_cancel₀ gpos.ne', one_smul]
  have d2 : q'.1 = pf.g q.2 • tubeDirection pf q' := by
    change q'.1 = pf.g q.2 • ((pf.g q'.2)⁻¹ • q'.1)
    rw [← height, smul_smul, mul_inv_cancel₀ gpos.ne', one_smul]
  rw [d1, d2, dir]

end Regular

section Range
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {c η : ℝ} (pf : TubeProfile c η) (r : ℝ) (a : Y → ℝ)

/-- A point of the tube region lies strictly between the heights of the two
rims. -/
theorem tubeRegion_height {q : Y × ℝ} (hq : q ∈ tubeRegion (Y := Y) c η) : |q.2| < c + η := by
  obtain ⟨hb,h1,h2⟩ := hq
  have low : -c - η < q.2 := by
    by_contra h
    exact h1 (mem_cutBody_of_low hb (not_lt.mp h))
  have hb' : ((q.1,-q.2) : Y × ℝ) ∈ unitBody := by
    change ‖q.1‖ ^ 2 + (-q.2) ^ 2 ≤ 1
    rw [neg_sq]
    exact hb
  have high : -c - η < -q.2 := by
    by_contra h
    exact h2 (mem_cutBody_of_low hb' (not_lt.mp h))
  rw [abs_lt]
  constructor <;> linarith

/-- In the unit body between the heights of the two rims the direction has
squared norm at most the squared stereographic radius of the rims. -/
theorem tubeDirection_norm_sq_le (hθ : c + η ≤ 1 / 8) {q : Y × ℝ}
    (hb : q ∈ unitBody) (hh : |q.2| ≤ c + η) :
    ‖tubeDirection pf q‖ ^ 2 ≤ (1 + (c + η)) / (1 - (c + η)) := by
  have gpos := pf.pos_g q.2 (lt_of_le_of_lt hh (by linarith))
  have wall := pf.wall q.2 hh
  have ball : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 := hb
  change ‖(pf.g q.2)⁻¹ • q.1‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, le_div_iff₀ (by linarith), mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  have h1 : ‖q.1‖ ^ 2 * (1 - (c + η)) ≤ (1 - q.2 ^ 2) * (1 - (c + η)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem tubeDirection_mem (hθ : c + η ≤ 1 / 8) {q : Y × ℝ}
    (hb : q ∈ unitBody) (hh : |q.2| ≤ c + η) : tubeDirection pf q ∈ exitDirections (Y := Y) := by
  rw [mem_exitDirections]
  have bound : (1 + (c + η)) / (1 - (c + η)) ≤ 9 / 7 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith [tubeDirection_norm_sq_le pf hθ hb hh]

/-- The unit body between the heights of the two rims lies in the domain of
the cylinder coordinate. -/
theorem mem_tubeDomain (hθ : c + η ≤ 1 / 8) {q : Y × ℝ}
    (hb : q ∈ unitBody) (hh : |q.2| ≤ c + η) : q ∈ tubeDomain pf :=
  ⟨lt_of_le_of_lt hh (by linarith),tubeDirection_mem pf hθ hb hh⟩

/-- The transverse coordinate lies in the closed unit ball. -/
theorem tubeMap_snd_norm_le (hθ : c + η ≤ 1 / 8) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η))) {q : Y × ℝ} (hb : q ∈ unitBody)
    (hh : |q.2| ≤ c + η) : ‖(tubeMap pf r a q).2‖ ≤ 1 := by
  have sq := tubeDirection_norm_sq_le pf hθ hb hh
  rw [← hr2] at sq
  have le : ‖tubeDirection pf q‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr.le).mp sq
  rw [tubeMap_snd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr,
    mul_one]
  exact le

/-- In the south regime the direction and the fibre parameter are those of
the rays from the south pole. -/
theorem south_polar {q : Y × ℝ} (low : q.2 ≤ -pf.κ) (hq : -1 < q.2) :
    tubeDirection pf q = (polarInverse q).1 ∧
      (1 + ‖tubeDirection pf q‖ ^ 2) / 2 * (1 + q.2) = (polarInverse q).2 := by
  have hs : 0 < 1 + q.2 := by linarith
  have dir : tubeDirection pf q = (1 + q.2)⁻¹ • q.1 := by
    change (pf.g q.2)⁻¹ • q.1 = _
    rw [pf.g_low q.2 low]
  refine ⟨dir,?_⟩
  rw [dir]
  change (1 + ‖(1 + q.2)⁻¹ • q.1‖ ^ 2) / 2 * (1 + q.2) =
    (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2))
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- In the north regime the direction and the fibre parameter are those of
the rays from the south pole through the mirror image. -/
theorem north_polar {q : Y × ℝ} (high : pf.κ ≤ q.2) (hq : q.2 < 1) :
    tubeDirection pf q = (polarInverse ((q.1,-q.2) : Y × ℝ)).1 ∧
      (1 + ‖tubeDirection pf q‖ ^ 2) / 2 * (1 - q.2) = (polarInverse ((q.1,-q.2) : Y × ℝ)).2 := by
  have hs : 0 < 1 - q.2 := by linarith
  have dir : tubeDirection pf q = (1 - q.2)⁻¹ • q.1 := by
    change (pf.g q.2)⁻¹ • q.1 = _
    rw [pf.g_high q.2 high]
  have dir' : (polarInverse ((q.1,-q.2) : Y × ℝ)).1 = (1 - q.2)⁻¹ • q.1 := by
    change (1 + -q.2)⁻¹ • q.1 = _
    rw [← sub_eq_add_neg]
  refine ⟨dir.trans dir'.symm,?_⟩
  rw [dir]
  change (1 + ‖(1 - q.2)⁻¹ • q.1‖ ^ 2) / 2 * (1 - q.2) =
    (‖q.1‖ ^ 2 + (1 + -q.2) ^ 2) / (2 * (1 + -q.2))
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← sub_eq_add_neg]
  field_simp
  ring

/-- The axial coordinate in the south regime: the fibre parameter minus the
exit time, minus one. -/
theorem tubeMap_fst_south {q : Y × ℝ} (low : q.2 ≤ -pf.κ) (hq : -1 < q.2) :
    (tubeMap pf r a q).1 = (polarInverse q).2 - a (polarInverse q).1 - 1 := by
  obtain ⟨dir,par⟩ := south_polar pf low hq
  rw [tubeMap_fst, pf.ψ_low q.2 low, ← par, ← dir]
  ring

/-- The axial coordinate in the north regime. -/
theorem tubeMap_fst_north {q : Y × ℝ} (high : pf.κ ≤ q.2) (hq : q.2 < 1) :
    (tubeMap pf r a q).1 = 1 + a (polarInverse ((q.1,-q.2) : Y × ℝ)).1 -
      (polarInverse ((q.1,-q.2) : Y × ℝ)).2 := by
  obtain ⟨dir,par⟩ := north_polar pf high hq
  rw [tubeMap_fst, pf.ψ_high q.2 high, ← par, ← dir]
  ring

/-- On the tube region the axial coordinate lies strictly between `-1` and
`1`. -/
theorem tubeMap_fst_mem (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (E : CutExit c η a)
    {q : Y × ℝ} (hq : q ∈ tubeRegion (Y := Y) c η) : (tubeMap pf r a q).1 ∈ Ioo (-1 : ℝ) 1 := by
  have hh := tubeRegion_height hq
  obtain ⟨hb,h1,h2⟩ := hq
  have hb' : ((q.1,-q.2) : Y × ℝ) ∈ unitBody := by
    change ‖q.1‖ ^ 2 + (-q.2) ^ 2 ≤ 1
    rw [neg_sq]
    exact hb
  have hl := (abs_lt.mp hh).1
  have hu := (abs_lt.mp hh).2
  have dirΓ := tubeDirection_mem pf hθ hb hh.le
  have face := E.face_height hη (by linarith) dirΓ
  have offset := E.offset_pos hc hη hθ dirΓ
  have hA : (0 : ℝ) < (1 + ‖tubeDirection pf q‖ ^ 2) / 2 := by positivity
  have κc := pf.κ_lt
  constructor
  · by_cases low : q.2 ≤ -pf.κ
    · have hq1 : -1 < q.2 := by linarith
      obtain ⟨dir,par⟩ := south_polar pf low hq1
      rw [tubeMap_fst_south pf r a low hq1]
      have back : polarMap (polarInverse q) = q := polarMap_polarInverse hq1
      have le1 : (polarInverse q).2 ≤ 1 := by
        have := (mem_unitBody_iff hq1).mp hb
        linarith
      have ge : (1 - (c + η)) / 4 < (polarInverse q).2 := by
        rw [← par]
        nlinarith [sq_nonneg ‖tubeDirection pf q‖]
      have notle : ¬ (polarInverse q).2 ≤ a (polarInverse q).1 := by
        intro le
        apply h1
        have mem := (E.cut (polarInverse q).1 (dir ▸ dirΓ) (polarInverse q).2
          ⟨ge,lt_of_le_of_lt le1 (by norm_num)⟩).mpr le
        have eq : (((polarInverse q).1,(polarInverse q).2) : Y × ℝ) = polarInverse q := rfl
        rw [eq, back] at mem
        exact mem
      linarith [not_le.mp notle]
    · have gt : -pf.κ < q.2 := not_le.mp low
      rw [tubeMap_fst]
      have ψge := pf.neg_one_le_ψ q.2
      have := mul_le_mul_of_nonneg_right ψge offset.le
      nlinarith
  · by_cases high : pf.κ ≤ q.2
    · have hq1 : q.2 < 1 := by linarith
      obtain ⟨dir,par⟩ := north_polar pf high hq1
      rw [tubeMap_fst_north pf r a high hq1]
      have hm1 : (-1 : ℝ) < ((q.1,-q.2) : Y × ℝ).2 := by
        change (-1 : ℝ) < -q.2
        linarith
      have back : polarMap (polarInverse ((q.1,-q.2) : Y × ℝ)) = ((q.1,-q.2) : Y × ℝ) :=
        polarMap_polarInverse hm1
      have le1 : (polarInverse ((q.1,-q.2) : Y × ℝ)).2 ≤ 1 := by
        have := (mem_unitBody_iff hm1).mp hb'
        linarith
      have ge : (1 - (c + η)) / 4 < (polarInverse ((q.1,-q.2) : Y × ℝ)).2 := by
        rw [← par]
        nlinarith [sq_nonneg ‖tubeDirection pf q‖]
      have notle : ¬ (polarInverse ((q.1,-q.2) : Y × ℝ)).2 ≤
          a (polarInverse ((q.1,-q.2) : Y × ℝ)).1 := by
        intro le
        apply h2
        have mem := (E.cut (polarInverse ((q.1,-q.2) : Y × ℝ)).1 (dir ▸ dirΓ)
          (polarInverse ((q.1,-q.2) : Y × ℝ)).2 ⟨ge,lt_of_le_of_lt le1 (by norm_num)⟩).mpr le
        have eq : (((polarInverse ((q.1,-q.2) : Y × ℝ)).1,
            (polarInverse ((q.1,-q.2) : Y × ℝ)).2) : Y × ℝ) =
              polarInverse ((q.1,-q.2) : Y × ℝ) := rfl
        rw [eq, back] at mem
        exact mem
      linarith [not_le.mp notle]
    · have lt : q.2 < pf.κ := not_le.mp high
      rw [tubeMap_fst]
      have ψle := pf.ψ_le_one q.2
      have := mul_le_mul_of_nonneg_right ψle offset.le
      nlinarith

/-- On the cut body between the heights of the rims the axial coordinate is
at most `-1`. -/
theorem tubeMap_fst_le_of_cut (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hc : 0 < c) (E : CutExit c η a)
    {q : Y × ℝ} (hq : q ∈ cutBody c η) (hh : |q.2| ≤ c + η) : (tubeMap pf r a q).1 ≤ -1 := by
  have hb : q ∈ unitBody := cutBody_subset_unitBody c η hq
  have height := cutBody_height hη (show c ≤ 1 by linarith) hq
  have low : q.2 ≤ -pf.κ := by linarith [pf.κ_lt]
  have hq1 : -1 < q.2 := by linarith [(abs_le.mp hh).1]
  obtain ⟨dir,par⟩ := south_polar pf low hq1
  have dirΓ := tubeDirection_mem pf hθ hb hh
  rw [tubeMap_fst_south pf r a low hq1]
  have back : polarMap (polarInverse q) = q := polarMap_polarInverse hq1
  have le1 : (polarInverse q).2 ≤ 1 := by
    have := (mem_unitBody_iff hq1).mp hb
    linarith
  have ge : (1 - (c + η)) / 4 < (polarInverse q).2 := by
    rw [← par]
    nlinarith [sq_nonneg ‖tubeDirection pf q‖, (abs_le.mp hh).1]
  have le := (E.cut (polarInverse q).1 (dir ▸ dirΓ) (polarInverse q).2
    ⟨ge,lt_of_le_of_lt le1 (by norm_num)⟩).mp (by
      have eq : (((polarInverse q).1,(polarInverse q).2) : Y × ℝ) = polarInverse q := rfl
      rw [eq, back]
      exact hq)
  linarith

/-- On the mirror image of the cut body between the heights of the rims the
axial coordinate is at least `1`. -/
theorem one_le_tubeMap_fst_of_cut (hη : 0 < η) (hθ : c + η ≤ 1 / 8) (hc : 0 < c)
    (E : CutExit c η a) {q : Y × ℝ} (hq : ((q.1,-q.2) : Y × ℝ) ∈ cutBody c η)
    (hh : |q.2| ≤ c + η) : 1 ≤ (tubeMap pf r a q).1 := by
  have hb' : ((q.1,-q.2) : Y × ℝ) ∈ unitBody := cutBody_subset_unitBody c η hq
  have hb : q ∈ unitBody := by
    have : ‖q.1‖ ^ 2 + (-q.2) ^ 2 ≤ 1 := hb'
    rw [neg_sq] at this
    exact this
  have height : -q.2 ≤ -c := cutBody_height hη (show c ≤ 1 by linarith) hq
  have high : pf.κ ≤ q.2 := by linarith [pf.κ_lt]
  have hq1 : q.2 < 1 := by linarith [(abs_le.mp hh).2]
  obtain ⟨dir,par⟩ := north_polar pf high hq1
  have dirΓ := tubeDirection_mem pf hθ hb hh
  rw [tubeMap_fst_north pf r a high hq1]
  have hm1 : (-1 : ℝ) < ((q.1,-q.2) : Y × ℝ).2 := by
    change (-1 : ℝ) < -q.2
    linarith
  have back : polarMap (polarInverse ((q.1,-q.2) : Y × ℝ)) = ((q.1,-q.2) : Y × ℝ) :=
    polarMap_polarInverse hm1
  have le1 : (polarInverse ((q.1,-q.2) : Y × ℝ)).2 ≤ 1 := by
    have := (mem_unitBody_iff hm1).mp hb'
    linarith
  have ge : (1 - (c + η)) / 4 < (polarInverse ((q.1,-q.2) : Y × ℝ)).2 := by
    rw [← par]
    nlinarith [sq_nonneg ‖tubeDirection pf q‖, (abs_le.mp hh).2]
  have le := (E.cut (polarInverse ((q.1,-q.2) : Y × ℝ)).1 (dir ▸ dirΓ)
    (polarInverse ((q.1,-q.2) : Y × ℝ)).2 ⟨ge,lt_of_le_of_lt le1 (by norm_num)⟩).mp (by
      have eq : (((polarInverse ((q.1,-q.2) : Y × ℝ)).1,
          (polarInverse ((q.1,-q.2) : Y × ℝ)).2) : Y × ℝ) =
            polarInverse ((q.1,-q.2) : Y × ℝ) := rfl
      rw [eq, back]
      exact hq)
  linarith

end Range

section Collar
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {c η : ℝ} (pf : TubeProfile c η) (r : ℝ) (hr : 0 < r) (a : Y → ℝ)
  (sa : ∀ y ∈ exitDirections (Y := Y), ContDiffAt ℝ ∞ a y)

/-- The model collar of the lower face in normal form:
`(s,x) ↦ κ (r x, a (r x) - s)`. -/
def modelCollar : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ) :=
  (shearChart r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2)) sa).trans polarChart

theorem modelCollar_apply (p : ℝ × Y) :
    modelCollar r hr a sa p = polarMap ((r • p.2,a (r • p.2) - p.1) : Y × ℝ) := rfl

theorem modelCollar_source :
    (modelCollar r hr a sa).source = {p | r • p.2 ∈ exitDirections (Y := Y) ∧
      0 < a (r • p.2) - p.1} := by
  ext p
  change (r • p.2 ∈ exitDirections (Y := Y) ∧
    (((r • p.2,a (r • p.2) - p.1) : Y × ℝ) ∈ (univ : Set Y) ×ˢ Ioi (0 : ℝ))) ↔ _
  simp

theorem contDiffOn_modelCollar :
    ContDiffOn ℝ ∞ (modelCollar r hr a sa) (modelCollar r hr a sa).source := by
  have src : (modelCollar r hr a sa).source ⊆
      (shearChart r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2)) sa).source := by
    change (shearChart r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2)) sa).source ∩
      _ ⊆ _
    exact inter_subset_left
  exact contDiff_polarMap.comp_contDiffOn
    ((contDiffOn_shearChart r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2)) sa).mono
      src)

theorem contDiffOn_modelCollar_symm :
    ContDiffOn ℝ ∞ (modelCollar r hr a sa).symm (modelCollar r hr a sa).target := by
  have tgt : (modelCollar r hr a sa).target = (polarChart (Y := Y)).target ∩
      (polarChart (Y := Y)).symm ⁻¹'
        (shearChart r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2)) sa).target :=
    OpenPartialHomeomorph.trans_target _ _
  rw [tgt]
  exact (contDiffOn_shearChart_symm r hr a (exitDirections (Y := Y)) (isOpen_capDirections (1 / 2))
    sa).comp (contDiffOn_polarInverse.mono inter_subset_left) (fun q hq => hq.2)

/-- Below the height `-κ` the cylinder coordinate inverts the lower collar
after the substitution `s = -u - 1`. -/
theorem modelCollar_tubeMap_south {q : Y × ℝ} (low : q.2 ≤ -pf.κ) (hq : -1 < q.2) :
    modelCollar r hr a sa (-(tubeMap pf r a q).1 - 1,(tubeMap pf r a q).2) = q := by
  obtain ⟨dir,_⟩ := south_polar pf low hq
  rw [modelCollar_apply]
  change polarMap ((r • (r⁻¹ • tubeDirection pf q),
    a (r • (r⁻¹ • tubeDirection pf q)) - (-(tubeMap pf r a q).1 - 1)) : Y × ℝ) = q
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, tubeMap_fst_south pf r a low hq, dir]
  have eq : a (polarInverse q).1 - (-((polarInverse q).2 - a (polarInverse q).1 - 1) - 1) =
      (polarInverse q).2 := by ring
  rw [eq]
  exact polarMap_polarInverse hq

/-- Above the height `κ` the cylinder coordinate inverts the mirrored
collar after the substitution `s = u - 1`. -/
theorem modelCollar_tubeMap_north {q : Y × ℝ} (high : pf.κ ≤ q.2) (hq : q.2 < 1) :
    modelCollar r hr a sa ((tubeMap pf r a q).1 - 1,(tubeMap pf r a q).2) =
      ((q.1,-q.2) : Y × ℝ) := by
  obtain ⟨dir,_⟩ := north_polar pf high hq
  rw [modelCollar_apply]
  change polarMap ((r • (r⁻¹ • tubeDirection pf q),
    a (r • (r⁻¹ • tubeDirection pf q)) - ((tubeMap pf r a q).1 - 1)) : Y × ℝ) = _
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, tubeMap_fst_north pf r a high hq, dir]
  have eq : a (polarInverse ((q.1,-q.2) : Y × ℝ)).1 -
      (1 + a (polarInverse ((q.1,-q.2) : Y × ℝ)).1 - (polarInverse ((q.1,-q.2) : Y × ℝ)).2 - 1) =
        (polarInverse ((q.1,-q.2) : Y × ℝ)).2 := by ring
  rw [eq]
  exact polarMap_polarInverse (show (-1 : ℝ) < -q.2 by linarith)

end Collar

end ExtendibilityPaper.SectionNine.ReverseArmTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmTube.exists_cutExit,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.simpleProfile,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.contDiffAt_tubeMap,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.injective_fderiv_tubeMap,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.injOn_tubeMap,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.tubeMap_snd_norm_le,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.tubeMap_fst_mem,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.tubeMap_fst_le_of_cut,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.one_le_tubeMap_fst_of_cut,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.modelCollar_tubeMap_south,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.modelCollar_tubeMap_north] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmTube.injective_fderiv_tubeMap
