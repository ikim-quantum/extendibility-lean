import ExtendibilityPaper.SectionNine.MergingNativeEndContactMaps
import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-!
# The eversion map at a cap of the unit ball

For a unit vector `q`, heights `0 < g₀ < g₁ < 1` and `0 < δ < 1`:

* `pushOut` first rescales radially, so that the ball of radius `1 - δ`
  goes into the ball of radius `g₀`, and then scales away from the pole `q`
  so that everything at height at most `g₀` leaves the unit ball;
* `squeeze` scales toward the pole so that the closed unit ball goes into
  the half-space of positive height;
* `evert = sphereInv ∘ squeeze ∘ sphereInv ∘ pushOut`.

Proved:

* `evert_eq_self`: `evert` is the identity where `‖x‖² ≥ t₁`, the height is
  at least `g₁` and at least `g₁ ‖x‖²`. This contains a neighborhood of the
  cap of the unit sphere above the height `g₁`.
* `pushOut_le_one`: if `‖pushOut x‖ ≤ 1` then `x` is in the closed unit
  ball, `(1 - δ)² < ‖x‖²` and `g₀ < ⟪q,x⟫`. So only a thin plate under the
  cap above `g₀` stays in the ball, and no exterior point enters it.
* `evert_outside`: if `1 < ‖pushOut x‖` then `1 < ‖evert x‖` and
  `0 < ⟪q, evert x⟫`.
* `evert_injOn`: `evert` is injective on `{x | 1 ≤ ‖pushOut x‖}`.
* `evert_regular`: where `1 < ‖pushOut x‖`, `evert` is smooth with
  injective differential.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Metric Function Filter Topology
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-! ### Profiles -/

/-- Half the width of the transition. -/
def evRampEps (g₀ g₁ : ℝ) : ℝ := (g₁ - g₀)/2

/-- A smooth nonincreasing function, zero above `g₁` and affine of slope
`-1` below `g₀`. -/
def evRamp (g₀ g₁ σ : ℝ) : ℝ := evRampEps g₀ g₁ * softPlus (((g₀ + g₁)/2 - σ)/evRampEps g₀ g₁)

/-- Minus the derivative of the profile. -/
def evRampStep (g₀ g₁ σ : ℝ) : ℝ := softStep (((g₀ + g₁)/2 - σ)/evRampEps g₀ g₁)

theorem evRamp_nonneg {g₀ g₁ : ℝ} (hg : g₀ < g₁) (σ : ℝ) : 0 ≤ evRamp g₀ g₁ σ :=
  mul_nonneg (by unfold evRampEps; linarith) (softPlus_nonneg _)

theorem evRamp_of_ge {g₀ g₁ σ : ℝ} (hg : g₀ < g₁) (h : g₁ ≤ σ) : evRamp g₀ g₁ σ = 0 := by
  have eps : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith
  unfold evRamp
  rw [softPlus_of_le,mul_zero]
  rw [div_le_iff₀ eps]
  unfold evRampEps
  linarith

theorem evRamp_of_le {g₀ g₁ σ : ℝ} (hg : g₀ < g₁) (h : σ ≤ g₀) :
    evRamp g₀ g₁ σ = (g₀ + g₁)/2 - σ := by
  have eps : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith
  unfold evRamp
  rw [softPlus_of_ge,mul_div_cancel₀ _ eps.ne']
  rw [le_div_iff₀ eps]
  unfold evRampEps
  linarith

theorem evRampStep_of_ge {g₀ g₁ σ : ℝ} (hg : g₀ < g₁) (h : g₁ ≤ σ) : evRampStep g₀ g₁ σ = 0 := by
  have eps : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith
  unfold evRampStep
  apply softStep_of_le
  rw [div_le_iff₀ eps]
  unfold evRampEps
  linarith

theorem antitone_evRamp {g₀ g₁ : ℝ} (hg : g₀ < g₁) : Antitone (evRamp g₀ g₁) := by
  have eps : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith
  intro σ σ' h
  unfold evRamp
  apply mul_le_mul_of_nonneg_left _ eps.le
  apply monotone_softPlus
  apply div_le_div_of_nonneg_right _ eps.le
  linarith

theorem contDiff_evRamp (g₀ g₁ : ℝ) : ContDiff ℝ ∞ (evRamp g₀ g₁) :=
  contDiff_const.mul (contDiff_softPlus.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem hasDerivAt_evRamp {g₀ g₁ : ℝ} (hg : g₀ < g₁) (σ : ℝ) :
    HasDerivAt (evRamp g₀ g₁) (-evRampStep g₀ g₁ σ) σ := by
  have eps : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith
  have inner : HasDerivAt (fun σ : ℝ => ((g₀ + g₁)/2 - σ)/evRampEps g₀ g₁)
      (-1/evRampEps g₀ g₁) σ := by
    have := ((hasDerivAt_id σ).const_sub ((g₀ + g₁)/2)).div_const (evRampEps g₀ g₁)
    simpa using this
  have comp := (hasDerivAt_softPlus (((g₀ + g₁)/2 - σ)/evRampEps g₀ g₁)).comp σ inner
  have all := comp.const_mul (evRampEps g₀ g₁)
  have value : evRampEps g₀ g₁ * (softStep (((g₀ + g₁)/2 - σ)/evRampEps g₀ g₁) *
      (-1/evRampEps g₀ g₁)) = -evRampStep g₀ g₁ σ := by
    unfold evRampStep
    field_simp
  rw [value] at all
  exact all

theorem evRampStep_nonneg (g₀ g₁ σ : ℝ) : 0 ≤ evRampStep g₀ g₁ σ := softStep_nonneg _
theorem evRampStep_le_one (g₀ g₁ σ : ℝ) : evRampStep g₀ g₁ σ ≤ 1 := softStep_le_one _

/-- A factor with positive height derivative gives a strictly increasing
height. -/
theorem strictMono_height {M M' : ℝ → ℝ} (hM : ∀ σ, HasDerivAt M (M' σ) σ)
    (pos : ∀ σ, 0 < M σ - M' σ * (1 - σ)) : StrictMono (fun σ => 1 - M σ * (1 - σ)) := by
  apply strictMono_of_deriv_pos
  intro σ
  have h : HasDerivAt (fun σ => 1 - M σ * (1 - σ)) (M σ - M' σ * (1 - σ)) σ := by
    have := ((hM σ).mul ((hasDerivAt_id' σ).const_sub 1)).const_sub 1
    convert this using 1
    ring
  rw [h.deriv]
  exact pos σ

/-! ### The push factor -/

/-- The factor of the scaling away from the pole. -/
def pushFactor (g₀ g₁ σ : ℝ) : ℝ := 1 + 2/(evRampEps g₀ g₁ * (1 - g₀)) * evRamp g₀ g₁ σ

/-- The factor of the scaling toward the pole. -/
def squeezeLam (g₀ g₁ : ℝ) : ℝ := 1/(1 + (g₀ + g₁)/4)

/-- A positive smooth function equal to `1 - σ` up to the height `g₁`. -/
def squeezeDen (g₁ σ : ℝ) : ℝ := smoothMax ((1 - g₁)/2) (1 - σ) ((1 - g₁)/2)

def squeezeFactor (g₀ g₁ σ : ℝ) : ℝ :=
  1 - squeezeLam g₀ g₁ * evRamp g₀ g₁ σ / squeezeDen g₁ σ

/-- The radial weight: `g₀` up to the squared radius `(1-δ)²` and `1` from
the midpoint of that and `1`. -/
def radialWeight (g₀ δ t : ℝ) : ℝ :=
  g₀ + (1 - g₀) * softStep ((2*t - (1 - δ)^2 - (1 + (1 - δ)^2)/2)/((1 - (1 - δ)^2)/2))

/-- Heights and width of an eversion at the pole `q`. -/
structure EvertParams {X : Type*} [NormedAddCommGroup X] (q : X) (g₀ g₁ δ : ℝ) : Prop where
  unit : ‖q‖ = 1
  pos : 0 < g₀
  lt : g₀ < g₁
  lt_one : g₁ < 1
  δpos : 0 < δ
  δlt : δ < 1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : X} {g₀ g₁ δ : ℝ}

section Factors
variable (P : EvertParams q g₀ g₁ δ)
include P

theorem EvertParams.eps_pos : 0 < evRampEps g₀ g₁ := by unfold evRampEps; linarith [P.lt]

theorem EvertParams.pushCoeff_pos : 0 < 2/(evRampEps g₀ g₁ * (1 - g₀)) :=
  div_pos two_pos (mul_pos P.eps_pos (by linarith [P.lt,P.lt_one]))

theorem EvertParams.one_le_pushFactor (σ : ℝ) : 1 ≤ pushFactor g₀ g₁ σ := by
  unfold pushFactor
  have := mul_nonneg P.pushCoeff_pos.le (evRamp_nonneg P.lt σ)
  linarith

theorem EvertParams.pushFactor_of_ge {σ : ℝ} (h : g₁ ≤ σ) : pushFactor g₀ g₁ σ = 1 := by
  unfold pushFactor
  rw [evRamp_of_ge P.lt h,mul_zero,add_zero]

theorem EvertParams.contDiff_pushFactor : ContDiff ℝ ∞ (pushFactor g₀ g₁) :=
  contDiff_const.add (contDiff_const.mul (contDiff_evRamp g₀ g₁))

theorem EvertParams.hasDerivAt_pushFactor (σ : ℝ) :
    HasDerivAt (pushFactor g₀ g₁)
      (-(2/(evRampEps g₀ g₁ * (1 - g₀)) * evRampStep g₀ g₁ σ)) σ := by
  have h := ((hasDerivAt_evRamp P.lt σ).const_mul (2/(evRampEps g₀ g₁ * (1 - g₀)))).const_add 1
  have e : 2/(evRampEps g₀ g₁ * (1 - g₀)) * -evRampStep g₀ g₁ σ =
      -(2/(evRampEps g₀ g₁ * (1 - g₀)) * evRampStep g₀ g₁ σ) := by ring
  rw [e] at h
  exact h

theorem EvertParams.push_quantity_pos (σ : ℝ) :
    0 < pushFactor g₀ g₁ σ - (-(2/(evRampEps g₀ g₁ * (1 - g₀)) * evRampStep g₀ g₁ σ)) * (1 - σ) := by
  have one := P.one_le_pushFactor σ
  have co := P.pushCoeff_pos
  by_cases h : σ ≤ 1
  · have := mul_nonneg (mul_nonneg co.le (evRampStep_nonneg g₀ g₁ σ)) (sub_nonneg.mpr h)
    linarith
  · rw [evRampStep_of_ge P.lt (by linarith [P.lt_one])]
    simp only [mul_zero,neg_zero,zero_mul,sub_zero]
    linarith

/-- Below the height `g₀` the push sends the height below `-1`. -/
theorem EvertParams.push_height_lt {σ : ℝ} (h : σ ≤ g₀) :
    1 - pushFactor g₀ g₁ σ * (1 - σ) < -1 := by
  have eps := P.eps_pos
  have gap : 0 < 1 - g₀ := by linarith [P.lt,P.lt_one]
  have low : evRampEps g₀ g₁ ≤ evRamp g₀ g₁ σ := by
    rw [evRamp_of_le P.lt h]
    unfold evRampEps
    linarith
  have factor : 1 + 2/(1 - g₀) ≤ pushFactor g₀ g₁ σ := by
    unfold pushFactor
    have e : 2/(evRampEps g₀ g₁ * (1 - g₀)) * evRampEps g₀ g₁ = 2/(1 - g₀) := by
      field_simp
    have := mul_le_mul_of_nonneg_left low P.pushCoeff_pos.le
    rw [e] at this
    linarith
  have pos : 0 < 1 + 2/(1 - g₀) := by positivity
  have prod : (1 + 2/(1 - g₀)) * (1 - g₀) ≤ pushFactor g₀ g₁ σ * (1 - σ) :=
    mul_le_mul factor (by linarith) gap.le (pos.le.trans factor)
  have value : (1 + 2/(1 - g₀)) * (1 - g₀) = (1 - g₀) + 2 := by
    field_simp
  rw [value] at prod
  linarith

theorem EvertParams.lam_pos : 0 < squeezeLam g₀ g₁ := by
  unfold squeezeLam
  exact one_div_pos.mpr (by linarith [P.pos,P.lt])

theorem EvertParams.lam_lt_one : squeezeLam g₀ g₁ < 1 := by
  unfold squeezeLam
  rw [div_lt_one (by linarith [P.pos,P.lt])]
  linarith [P.pos,P.lt]

theorem EvertParams.den_pos (σ : ℝ) : 0 < squeezeDen g₁ σ := by
  have half : 0 < (1 - g₁)/2 := by linarith [P.lt_one]
  exact half.trans_le (le_smoothMax_right half _ _)

theorem EvertParams.den_of_le {σ : ℝ} (h : σ ≤ g₁) : squeezeDen g₁ σ = 1 - σ := by
  have half : 0 < (1 - g₁)/2 := by linarith [P.lt_one]
  exact smoothMax_of_le half (by linarith)

theorem EvertParams.squeezeFactor_le_one (σ : ℝ) : squeezeFactor g₀ g₁ σ ≤ 1 := by
  unfold squeezeFactor
  have := div_nonneg (mul_nonneg P.lam_pos.le (evRamp_nonneg P.lt σ)) (P.den_pos σ).le
  linarith

theorem EvertParams.squeezeFactor_of_ge {σ : ℝ} (h : g₁ ≤ σ) : squeezeFactor g₀ g₁ σ = 1 := by
  unfold squeezeFactor
  rw [evRamp_of_ge P.lt h,mul_zero,zero_div,sub_zero]

/-- The height after the squeeze. -/
theorem EvertParams.squeeze_height (σ : ℝ) :
    1 - squeezeFactor g₀ g₁ σ * (1 - σ) = σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ := by
  by_cases h : σ ≤ g₁
  · have ne : (1 - σ) ≠ 0 := by linarith [P.lt_one]
    unfold squeezeFactor
    rw [P.den_of_le h]
    field_simp
    ring
  · have ge : g₁ ≤ σ := le_of_not_ge h
    rw [P.squeezeFactor_of_ge ge,evRamp_of_ge P.lt ge]
    ring

theorem EvertParams.hasDerivAt_squeeze_height (σ : ℝ) :
    HasDerivAt (fun σ => σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ)
      (1 - squeezeLam g₀ g₁ * evRampStep g₀ g₁ σ) σ := by
  have h := (hasDerivAt_id' σ).add ((hasDerivAt_evRamp P.lt σ).const_mul (squeezeLam g₀ g₁))
  have e : 1 + squeezeLam g₀ g₁ * -evRampStep g₀ g₁ σ =
      1 - squeezeLam g₀ g₁ * evRampStep g₀ g₁ σ := by ring
  rw [e] at h
  exact h

theorem EvertParams.squeeze_slope_pos (σ : ℝ) :
    0 < 1 - squeezeLam g₀ g₁ * evRampStep g₀ g₁ σ := by
  have := mul_le_mul_of_nonneg_left (evRampStep_le_one g₀ g₁ σ) P.lam_pos.le
  linarith [P.lam_lt_one]

theorem EvertParams.strictMono_squeeze_height :
    StrictMono (fun σ => σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ) := by
  apply strictMono_of_deriv_pos
  intro σ
  rw [(P.hasDerivAt_squeeze_height σ).deriv]
  exact P.squeeze_slope_pos σ

theorem EvertParams.squeezeFactor_pos (σ : ℝ) : 0 < squeezeFactor g₀ g₁ σ := by
  by_cases h : g₁ ≤ σ
  · rw [P.squeezeFactor_of_ge h]
    exact one_pos
  · have lt : σ < g₁ := lt_of_not_ge h
    have mono := P.strictMono_squeeze_height lt
    change σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ < g₁ + squeezeLam g₀ g₁ * evRamp g₀ g₁ g₁ at mono
    rw [evRamp_of_ge P.lt le_rfl,mul_zero,add_zero,← P.squeeze_height σ] at mono
    have gap : 0 < 1 - σ := by linarith [P.lt_one]
    have prod : 0 < squeezeFactor g₀ g₁ σ * (1 - σ) := by linarith [P.lt_one]
    exact pos_of_mul_pos_left prod gap.le

/-- The squeeze sends heights from `-1` on to positive heights. -/
theorem EvertParams.squeeze_height_pos {σ : ℝ} (h : -1 ≤ σ) :
    0 < σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ := by
  have base : 0 < -1 + squeezeLam g₀ g₁ * evRamp g₀ g₁ (-1) := by
    rw [evRamp_of_le P.lt (by linarith [P.pos])]
    unfold squeezeLam
    have pos : 0 < 1 + (g₀ + g₁)/4 := by linarith [P.pos,P.lt]
    have : 1/(1 + (g₀ + g₁)/4) * ((g₀ + g₁)/2 - -1) = ((g₀ + g₁)/2 + 1)/(1 + (g₀ + g₁)/4) := by
      ring
    rw [this]
    have big : 1 < ((g₀ + g₁)/2 + 1)/(1 + (g₀ + g₁)/4) := by
      rw [one_lt_div pos]
      linarith [P.pos,P.lt]
    linarith
  exact base.trans_le (P.strictMono_squeeze_height.monotone h)

theorem EvertParams.contDiff_squeezeFactor : ContDiff ℝ ∞ (squeezeFactor g₀ g₁) := by
  have den : ContDiff ℝ ∞ (squeezeDen g₁) :=
    (contDiff_smoothMax ((1 - g₁)/2)).comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const)
  exact contDiff_const.sub ((contDiff_const.mul (contDiff_evRamp g₀ g₁)).div den
    (fun σ => (P.den_pos σ).ne'))

/-- The regularity quantity of the squeeze factor. -/
theorem EvertParams.squeeze_quantity (σ : ℝ) :
    squeezeFactor g₀ g₁ σ - deriv (squeezeFactor g₀ g₁) σ * (1 - σ) =
      1 - squeezeLam g₀ g₁ * evRampStep g₀ g₁ σ := by
  have dM : HasDerivAt (squeezeFactor g₀ g₁) (deriv (squeezeFactor g₀ g₁) σ) σ :=
    ((P.contDiff_squeezeFactor.differentiable (by simp)) σ).hasDerivAt
  have h1 : HasDerivAt (fun σ => 1 - squeezeFactor g₀ g₁ σ * (1 - σ))
      (squeezeFactor g₀ g₁ σ - deriv (squeezeFactor g₀ g₁) σ * (1 - σ)) σ := by
    have := (dM.mul ((hasDerivAt_id' σ).const_sub 1)).const_sub 1
    convert this using 1
    ring
  have same : (fun σ => 1 - squeezeFactor g₀ g₁ σ * (1 - σ)) =
      fun σ => σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ := funext P.squeeze_height
  rw [same] at h1
  exact h1.unique (P.hasDerivAt_squeeze_height σ)

theorem EvertParams.weight_bounds (t : ℝ) :
    g₀ ≤ radialWeight g₀ δ t ∧ radialWeight g₀ δ t ≤ 1 := by
  unfold radialWeight
  have gap : 0 ≤ 1 - g₀ := by linarith [P.lt,P.lt_one]
  have lo := mul_nonneg gap (softStep_nonneg
    ((2*t - (1 - δ)^2 - (1 + (1 - δ)^2)/2)/((1 - (1 - δ)^2)/2)))
  have hi := mul_le_mul_of_nonneg_left (softStep_le_one
    ((2*t - (1 - δ)^2 - (1 + (1 - δ)^2)/2)/((1 - (1 - δ)^2)/2))) gap
  constructor <;> linarith

theorem EvertParams.width_pos : 0 < (1 - (1 - δ)^2)/2 := by
  have := P.δpos
  have := P.δlt
  nlinarith

theorem EvertParams.weight_of_le {t : ℝ} (h : t ≤ (1 - δ)^2) : radialWeight g₀ δ t = g₀ := by
  unfold radialWeight
  rw [softStep_of_le,mul_zero,add_zero]
  rw [div_le_iff₀ P.width_pos]
  linarith

theorem EvertParams.weight_of_ge {t : ℝ} (h : (1 + (1 - δ)^2)/2 ≤ t) :
    radialWeight g₀ δ t = 1 := by
  unfold radialWeight
  rw [softStep_of_ge,mul_one]
  · ring
  · rw [le_div_iff₀ P.width_pos]
    linarith

theorem EvertParams.monotone_weight : Monotone (radialWeight g₀ δ) := by
  intro t t' h
  unfold radialWeight
  have gap : 0 ≤ 1 - g₀ := by linarith [P.lt,P.lt_one]
  have := mul_le_mul_of_nonneg_left (monotone_softStep
    (div_le_div_of_nonneg_right (show 2*t - (1 - δ)^2 - (1 + (1 - δ)^2)/2 ≤
      2*t' - (1 - δ)^2 - (1 + (1 - δ)^2)/2 by linarith) P.width_pos.le)) gap
  linarith

theorem EvertParams.contDiff_weight : ContDiff ℝ ∞ (radialWeight g₀ δ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_softStep.comp
    ((((contDiff_const.mul contDiff_id).sub contDiff_const).sub contDiff_const).div_const _)))

end Factors

/-! ### The maps -/

/-- Radial rescaling followed by the scaling away from the pole. -/
def pushOut (q : X) (g₀ g₁ δ : ℝ) (x : X) : X :=
  poleScale q (pushFactor g₀ g₁) (radialScale (radialWeight g₀ δ) x)

/-- The scaling toward the pole. -/
def squeeze (q : X) (g₀ g₁ : ℝ) (y : X) : X := poleScale q (squeezeFactor g₀ g₁) y

/-- The eversion map. -/
def evert (q : X) (g₀ g₁ δ : ℝ) (x : X) : X :=
  sphereInv (squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ x)))

section Maps
variable (P : EvertParams q g₀ g₁ δ)
include P

theorem EvertParams.contDiff_pushOut : ContDiff ℝ ∞ (pushOut q g₀ g₁ δ) :=
  (contDiff_poleScale P.contDiff_pushFactor).comp (contDiff_radialScale P.contDiff_weight)

theorem EvertParams.contDiff_squeeze : ContDiff ℝ ∞ (squeeze q g₀ g₁) :=
  contDiff_poleScale P.contDiff_squeezeFactor

theorem EvertParams.pushOut_injective : Injective (pushOut q g₀ g₁ δ) :=
  (poleScale_injective P.unit (fun σ => one_pos.trans_le (P.one_le_pushFactor σ))
    (strictMono_height P.hasDerivAt_pushFactor P.push_quantity_pos)).comp
    (radialScale_injective (fun t => P.pos.trans_le (P.weight_bounds t).1) P.monotone_weight)

theorem EvertParams.squeeze_injective : Injective (squeeze q g₀ g₁) := by
  apply poleScale_injective P.unit P.squeezeFactor_pos
  have same : (fun σ => 1 - squeezeFactor g₀ g₁ σ * (1 - σ)) =
      fun σ => σ + squeezeLam g₀ g₁ * evRamp g₀ g₁ σ := funext P.squeeze_height
  rw [same]
  exact P.strictMono_squeeze_height

theorem EvertParams.pushOut_regular (x : X) : Injective (fderiv ℝ (pushOut q g₀ g₁ δ) x) := by
  have dw : HasDerivAt (radialWeight g₀ δ) (deriv (radialWeight g₀ δ) (‖x‖^2)) (‖x‖^2) :=
    ((P.contDiff_weight.differentiable (by simp)) _).hasDerivAt
  apply injective_fderiv_comp
    (((contDiff_poleScale P.contDiff_pushFactor).differentiable (by simp)) _)
    (((contDiff_radialScale P.contDiff_weight).differentiable (by simp)) x)
  · exact poleScale_fderiv_injective P.unit (P.hasDerivAt_pushFactor _)
      (one_pos.trans_le (P.one_le_pushFactor _)) (P.push_quantity_pos _).ne'
  · exact radialScale_fderiv_injective dw (P.pos.trans_le (P.weight_bounds _).1)
      P.monotone_weight.deriv_nonneg

theorem EvertParams.squeeze_regular (y : X) : Injective (fderiv ℝ (squeeze q g₀ g₁) y) := by
  have dM : HasDerivAt (squeezeFactor g₀ g₁) (deriv (squeezeFactor g₀ g₁) ⟪q,y⟫_ℝ) ⟪q,y⟫_ℝ :=
    ((P.contDiff_squeezeFactor.differentiable (by simp)) _).hasDerivAt
  apply poleScale_fderiv_injective P.unit dM (P.squeezeFactor_pos _)
  rw [P.squeeze_quantity]
  exact (P.squeeze_slope_pos _).ne'

/-- **Only a thin plate under the cap stays in the unit ball.** -/
theorem EvertParams.pushOut_le_one {x : X} (h : ‖pushOut q g₀ g₁ δ x‖ ≤ 1) :
    ‖x‖ ≤ 1 ∧ (1 - δ)^2 < ‖x‖^2 ∧ g₀ < ⟪q,x⟫_ℝ := by
  have wpos := fun t => P.pos.trans_le (P.weight_bounds t).1
  have inner := norm_le_of_norm_poleScale_le P.unit (P.one_le_pushFactor _) h
  have nrm := norm_radialScale (w := radialWeight g₀ δ) x (wpos _).le
  have small : ‖x‖ ≤ 1 := by
    by_contra big
    have gt : 1 < ‖x‖ := lt_of_not_ge big
    have one : radialWeight g₀ δ (‖x‖^2) = 1 := P.weight_of_ge (by
      have := P.δpos
      have := P.δlt
      nlinarith)
    rw [nrm,one,one_mul] at inner
    linarith
  have height : g₀ < ⟪q,radialScale (radialWeight g₀ δ) x⟫_ℝ := by
    by_contra low
    have lt := P.push_height_lt (le_of_not_gt low)
    rw [← inner_poleScale P.unit] at lt
    have cs := abs_real_inner_le_norm q (poleScale q (pushFactor g₀ g₁)
      (radialScale (radialWeight g₀ δ) x))
    rw [P.unit,one_mul] at cs
    have := (abs_le.mp cs).1
    change ‖pushOut q g₀ g₁ δ x‖ ≤ 1 at h
    change -‖pushOut q g₀ g₁ δ x‖ ≤ _ at this
    linarith
  unfold radialScale at height
  rw [real_inner_smul_right] at height
  have cs := abs_real_inner_le_norm q x
  rw [P.unit,one_mul] at cs
  have innerLe : ⟪q,x⟫_ℝ ≤ ‖x‖ := (le_abs_self _).trans cs
  have wb := P.weight_bounds (‖x‖^2)
  have innerPos : 0 < ⟪q,x⟫_ℝ := by
    by_contra neg
    have := mul_nonpos_of_nonneg_of_nonpos (wpos (‖x‖^2)).le (le_of_not_gt neg)
    linarith [P.pos]
  refine ⟨small,?_,?_⟩
  · by_contra low
    rw [P.weight_of_le (le_of_not_gt low)] at height
    nlinarith [P.pos]
  · nlinarith

/-- An exterior point stays exterior under the push. -/
theorem EvertParams.one_lt_pushOut {x : X} (h : 1 < ‖x‖) : 1 < ‖pushOut q g₀ g₁ δ x‖ := by
  by_contra le
  linarith [(P.pushOut_le_one (le_of_not_gt le)).1]

/-- The squeeze of a nonzero point of the closed unit ball has positive
height and, in the open ball, stays in the open ball. -/
theorem EvertParams.squeeze_ball {y : X} (hy : ‖y‖ ≤ 1) :
    0 < ⟪q,squeeze q g₀ g₁ y⟫_ℝ ∧ (‖y‖ < 1 → ‖squeeze q g₀ g₁ y‖ < 1) := by
  have cs := abs_real_inner_le_norm q y
  rw [P.unit,one_mul] at cs
  have low : -1 ≤ ⟪q,y⟫_ℝ := by linarith [(abs_le.mp cs).1]
  constructor
  · unfold squeeze
    rw [inner_poleScale P.unit,P.squeeze_height]
    exact P.squeeze_height_pos low
  · intro lt
    exact norm_poleScale_lt P.unit (P.squeezeFactor_pos _) (P.squeezeFactor_le_one _) lt

theorem EvertParams.squeeze_ne_zero {y : X} (hy : ‖y‖ ≤ 1) : squeeze q g₀ g₁ y ≠ 0 := by
  intro zero
  have := (P.squeeze_ball hy).1
  rw [zero,inner_zero_right] at this
  exact lt_irrefl _ this

theorem EvertParams.pushOut_ne_zero {x : X} (h : 1 ≤ ‖pushOut q g₀ g₁ δ x‖) :
    pushOut q g₀ g₁ δ x ≠ 0 := by
  intro zero
  rw [zero,norm_zero] at h
  linarith

/-- **Points pushed out of the ball are sent outside the ball, on the side
of the pole.** -/
theorem EvertParams.evert_outside {x : X} (h : 1 < ‖pushOut q g₀ g₁ δ x‖) :
    1 < ‖evert q g₀ g₁ δ x‖ ∧ 0 < ⟪q,evert q g₀ g₁ δ x⟫_ℝ := by
  have pos : 0 < ‖pushOut q g₀ g₁ δ x‖ := by linarith
  have inv : ‖sphereInv (pushOut q g₀ g₁ δ x)‖ < 1 := by
    rw [norm_sphereInv]
    exact inv_lt_one_of_one_lt₀ h
  obtain ⟨height,ball⟩ := P.squeeze_ball inv.le
  have small := ball inv
  have ne := P.squeeze_ne_zero inv.le
  have npos : 0 < ‖squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ x))‖ := norm_pos_iff.mpr ne
  constructor
  · unfold evert
    rw [norm_sphereInv]
    exact (one_lt_inv₀ npos).mpr small
  · unfold evert
    rw [inner_sphereInv]
    positivity

/-- **The eversion is injective on the points not pushed into the open
ball.** -/
theorem EvertParams.evert_injOn : InjOn (evert q g₀ g₁ δ) {x | 1 ≤ ‖pushOut q g₀ g₁ δ x‖} := by
  intro x hx x' hx' eq
  have inside : ∀ z : X, 1 ≤ ‖pushOut q g₀ g₁ δ z‖ → ‖sphereInv (pushOut q g₀ g₁ δ z)‖ ≤ 1 := by
    intro z hz
    rw [norm_sphereInv]
    exact inv_le_one_of_one_le₀ hz
  have ne := P.squeeze_ne_zero (inside x hx)
  have ne' := P.squeeze_ne_zero (inside x' hx')
  unfold evert at eq
  have step1 := congrArg sphereInv eq
  rw [sphereInv_sphereInv ne,sphereInv_sphereInv ne'] at step1
  have step2 := congrArg sphereInv (P.squeeze_injective step1)
  rw [sphereInv_sphereInv (P.pushOut_ne_zero hx),sphereInv_sphereInv (P.pushOut_ne_zero hx')]
    at step2
  exact P.pushOut_injective step2

/-- **Where the push leaves the unit ball the eversion is smooth with
injective differential.** -/
theorem EvertParams.evert_regular {x : X} (h : 1 < ‖pushOut q g₀ g₁ δ x‖) :
    ContDiffAt ℝ ∞ (evert q g₀ g₁ δ) x ∧ Injective (fderiv ℝ (evert q g₀ g₁ δ) x) := by
  have hp : pushOut q g₀ g₁ δ x ≠ 0 := P.pushOut_ne_zero h.le
  have inv : ‖sphereInv (pushOut q g₀ g₁ δ x)‖ ≤ 1 := by
    rw [norm_sphereInv]
    exact inv_le_one_of_one_le₀ h.le
  have ne := P.squeeze_ne_zero inv
  have s1 : ContDiffAt ℝ ∞ (pushOut q g₀ g₁ δ) x := P.contDiff_pushOut.contDiffAt
  have s2 : ContDiffAt ℝ ∞ (sphereInv ∘ pushOut q g₀ g₁ δ) x :=
    ContDiffAt.comp x (contDiffAt_sphereInv hp) s1
  have s3 : ContDiffAt ℝ ∞ (squeeze q g₀ g₁ ∘ (sphereInv ∘ pushOut q g₀ g₁ δ)) x :=
    ContDiffAt.comp x P.contDiff_squeeze.contDiffAt s2
  have s4 : ContDiffAt ℝ ∞ (sphereInv ∘ (squeeze q g₀ g₁ ∘ (sphereInv ∘ pushOut q g₀ g₁ δ))) x :=
    ContDiffAt.comp x (contDiffAt_sphereInv ne) s3
  have r1 := P.pushOut_regular x
  have r2 : Injective (fderiv ℝ (sphereInv ∘ pushOut q g₀ g₁ δ) x) :=
    injective_fderiv_comp ((contDiffAt_sphereInv hp).differentiableAt (by simp))
      (s1.differentiableAt (by simp)) (sphereInv_fderiv_injective hp) r1
  have r3 : Injective (fderiv ℝ (squeeze q g₀ g₁ ∘ (sphereInv ∘ pushOut q g₀ g₁ δ)) x) :=
    injective_fderiv_comp ((P.contDiff_squeeze.differentiable (by simp)) _)
      (s2.differentiableAt (by simp)) (P.squeeze_regular _) r2
  have r4 : Injective (fderiv ℝ
      (sphereInv ∘ (squeeze q g₀ g₁ ∘ (sphereInv ∘ pushOut q g₀ g₁ δ))) x) :=
    injective_fderiv_comp ((contDiffAt_sphereInv ne).differentiableAt (by simp))
      (s3.differentiableAt (by simp)) (sphereInv_fderiv_injective ne) r3
  exact ⟨s4,r4⟩

/-- **The eversion is the identity near the cap above the height `g₁`.** -/
theorem EvertParams.evert_eq_self {x : X} (radius : (1 + (1 - δ)^2)/2 ≤ ‖x‖^2)
    (height : g₁ ≤ ⟪q,x⟫_ℝ) (ratio : g₁ * ‖x‖^2 ≤ ⟪q,x⟫_ℝ) : evert q g₀ g₁ δ x = x := by
  have hx : x ≠ 0 := by
    intro zero
    rw [zero,norm_zero] at radius
    have := P.δlt
    have := P.δpos
    nlinarith
  have npos : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) 2
  have push : pushOut q g₀ g₁ δ x = x := by
    unfold pushOut
    rw [radialScale_of_one (P.weight_of_ge radius)]
    exact poleScale_of_one (P.pushFactor_of_ge height)
  have sq : squeeze q g₀ g₁ (sphereInv x) = sphereInv x := by
    unfold squeeze
    apply poleScale_of_one
    apply P.squeezeFactor_of_ge
    rw [inner_sphereInv,le_div_iff₀ npos]
    exact ratio
  unfold evert
  rw [push,sq,sphereInv_sphereInv hx]

end Maps

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.pushOut_le_one,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.one_lt_pushOut,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_outside,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_eq_self] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_regular
