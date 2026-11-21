import ExtendibilityPaper.SectionNine.RetractionProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The signed normal offsets of a straight arm in Lemma 9.9 do not
intersect at depths up to w/10, uniformly in the bend position. -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Real Set
open scoped ContDiff

private def scale (R : ℝ → ℝ) (x : ℝ) := √(1+(deriv R x)^2)

private theorem one_le_scale (R : ℝ → ℝ) (x : ℝ) : 1 ≤ scale R x := by
  unfold scale
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (deriv R x)]

/-- Axial and radial coordinates of the normal offset of the arm graph. -/
def offset (R : ℝ → ℝ) (x s : ℝ) : ℝ × ℝ :=
  (x - (s / scale R x) * deriv R x, R x + s / scale R x)

private theorem offset_root {R : ℝ → ℝ} (x s : ℝ) :
    (x-(offset R x s).1) + (R x-(offset R x s).2)*deriv R x = 0 := by
  unfold offset
  ring

/-- Strict convexity of the squared-distance function around the graph
gives global uniqueness of the foot point for bounded normal offsets. -/
theorem offset_injective {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    {b c w : ℝ} (hw : 0 < w) (hcw : c + w/10 < w)
    (range : ∀ x, b-c ≤ R x ∧ R x ≤ b)
    (curv : ∀ x, |deriv (deriv R) x| ≤ 1/w)
    {x y s t : ℝ} (hs : |s| ≤ w/10) (eq : offset R x s = offset R y t) : x = y ∧ s = t := by
  let X := (offset R x s).1
  let Y := (offset R x s).2
  have h₁ : ∀ z, |R z-Y| ≤ c + w/10 := by
    intro z
    have hp := one_le_scale R x
    have hpos : 0 < scale R x := by linarith
    have hdist : |s / scale R x| ≤ w/10 := by
      rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
      nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hp)]
    obtain ⟨hl,hu⟩ := abs_le.mp hdist
    change |R z-(R x+s/scale R x)| ≤ _
    exact abs_le.mpr ⟨by linarith [(range z).1,(range x).2],
      by linarith [(range x).1,(range z).2]⟩
  let f (z : ℝ) := (z-X) + (R z-Y)*deriv R z
  have ⟨dR,ddR⟩ := contDiff_infty_iff_deriv.mp hR
  have d₂ := (contDiff_infty_iff_deriv.mp ddR).1
  have hm : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro z
    have deriv_eq := (((hasDerivAt_id z).sub_const X).add
      (((dR z).hasDerivAt.sub_const Y).mul (d₂ z).hasDerivAt)).deriv
    change 0 < deriv (fun z => (z-X) + (R z-Y)*deriv R z) z
    rw [show deriv (fun z => (z-X) + (R z-Y)*deriv R z) z =
        1+(deriv R z * deriv R z + (R z-Y)*deriv (deriv R) z) from deriv_eq]
    have hb := mul_le_mul (h₁ z) (curv z) (abs_nonneg _) ((abs_nonneg _).trans (h₁ z))
    rw [← abs_mul] at hb
    have hlt : (c+w/10)*(1/w) < 1 := by
      rw [mul_one_div, div_lt_one hw]; exact hcw
    linarith [neg_abs_le ((R z-Y)*deriv (deriv R) z),mul_self_nonneg (deriv R z)]
  have hx : f x = 0 := offset_root x s
  have hy : f y = 0 := by
    dsimp only [f,X,Y]
    rw [eq]
    exact offset_root y t
  obtain rfl := hm.injective (hx.trans hy.symm)
  have he := congrArg Prod.snd eq
  change R x + s/scale R x = R x + t/scale R x at he
  have hp := one_le_scale R x
  exact ⟨rfl,(div_left_inj' (by linarith : scale R x ≠ 0)).mp (add_left_cancel he)⟩

/-- The radius of the offset stays positive, so the transverse unit
direction can also be recovered in arbitrary dimension. -/
theorem arm_normal_collar {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∃ w₀ : ℝ, ∀ w ≥ w₀, ∀ len x s, |s| ≤ w/10 →
      0 < (offset (arm w p c len) x s).2 ∧ ∀ y t,
      offset (arm w p c len) x s = offset (arm w p c len) y t → x = y ∧ s = t := by
  obtain ⟨w₁,hd⟩ := uniform_derivative_bounds hp hc
  refine ⟨max w₁ (10*c),?_⟩
  intro w hw len x s hs
  have hc' := (le_max_right w₁ (10*c)).trans hw
  have hw' : 0 < w := by linarith
  have hlo := (bounds (w := w) (p := p) (len := len) (x := x) hc.le).1
  have hscale := one_le_scale (arm w p c len) x
  constructor
  · change 0 < arm w p c len x + s / scale _ x
    have hlow : -(w/10) ≤ s / scale (arm w p c len) x := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [(abs_le.mp hs).1, mul_nonneg hw'.le (sub_nonneg.mpr hscale)]
    linarith
  · intro y t he
    exact offset_injective (smooth _ _ _ _) hw' (by linarith : c+w/10 < w)
      (fun _ => bounds hc.le) (fun z => (hd w ((le_max_left _ _).trans hw) len z).2) hs he

end ExtendibilityPaper.SectionNine.Retraction
