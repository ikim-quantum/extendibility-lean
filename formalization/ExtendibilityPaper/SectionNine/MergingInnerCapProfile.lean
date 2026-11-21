import ExtendibilityPaper.SectionNine.MergingSmoothMin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth step with explicit first and second order constants

`ramp` is `C∞`, vanishes on `(-∞,-2]`, equals one on `[2,∞)`, is monotone,
has slope in `[0,1/2]`, and its slope is Lipschitz with constant `4`. It is
the symmetric difference quotient of the primitive `softPlus` of the standard
step, so all constants come from the explicit slope bound of that step.

`C11 φ A L M` records a smooth scalar function with global Lipschitz constant
`L` whose differential is `M`-Lipschitz on the set `A`. The two closure rules
proved here, composition with a one-variable profile and products of
functions bounded by one, give explicit constants for every cutoff used in
the inner cap disk. No compactness or dimension enters.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-! ### The ramp -/

/-- A smooth monotone step from `0` on `(-∞,-2]` to `1` on `[2,∞)`. -/
def ramp (t : ℝ) : ℝ := (softPlus (t + 1) - softPlus (t - 1)) / 2

/-- The derivative of the ramp. -/
def rampSlope (t : ℝ) : ℝ := (softStep (t + 1) - softStep (t - 1)) / 2

theorem hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (rampSlope t) t :=
  (((hasDerivAt_softPlus (t + 1)).comp_add_const t 1).sub
    ((hasDerivAt_softPlus (t - 1)).comp_sub_const t 1)).div_const 2

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  ((contDiff_softPlus.comp (contDiff_id.add contDiff_const)).sub
    (contDiff_softPlus.comp (contDiff_id.sub contDiff_const))).div_const 2

theorem rampSlope_nonneg (t : ℝ) : 0 ≤ rampSlope t := by
  have h := monotone_softStep (show t - 1 ≤ t + 1 by linarith)
  unfold rampSlope
  linarith

theorem rampSlope_le (t : ℝ) : rampSlope t ≤ 1/2 := by
  have h1 := softStep_le_one (t + 1)
  have h0 := softStep_nonneg (t - 1)
  unfold rampSlope
  linarith

theorem abs_rampSlope_le (t : ℝ) : |rampSlope t| ≤ 1/2 := by
  rw [abs_of_nonneg (rampSlope_nonneg t)]
  exact rampSlope_le t

theorem abs_rampSlope_sub_le (t t' : ℝ) : |rampSlope t - rampSlope t'| ≤ 4 * |t - t'| := by
  have h1 := abs_softStep_sub_le (t + 1) (t' + 1)
  have h2 := abs_softStep_sub_le (t - 1) (t' - 1)
  have e1 : t + 1 - (t' + 1) = t - t' := by ring
  have e2 : t - 1 - (t' - 1) = t - t' := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hform : rampSlope t - rampSlope t' =
      ((softStep (t + 1) - softStep (t' + 1)) - (softStep (t - 1) - softStep (t' - 1))) / 2 := by
    unfold rampSlope; ring
  rw [hform, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have htri := abs_sub (softStep (t + 1) - softStep (t' + 1)) (softStep (t - 1) - softStep (t' - 1))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

theorem ramp_of_le {t : ℝ} (ht : t ≤ -2) : ramp t = 0 := by
  rw [ramp, softPlus_of_le (by linarith), softPlus_of_le (by linarith)]
  norm_num

theorem ramp_of_ge {t : ℝ} (ht : 2 ≤ t) : ramp t = 1 := by
  rw [ramp, softPlus_of_ge (by linarith), softPlus_of_ge (by linarith)]
  ring

theorem monotone_ramp : Monotone ramp :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_ramp t).differentiableAt) fun t => by
    rw [(hasDerivAt_ramp t).deriv]; exact rampSlope_nonneg t

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  rcases le_total t (-2) with ht | ht
  · rw [ramp_of_le ht]
  · exact (ramp_of_le le_rfl).symm.le.trans (monotone_ramp ht)

theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := by
  rcases le_total 2 t with ht | ht
  · rw [ramp_of_ge ht]
  · exact (monotone_ramp ht).trans (ramp_of_ge le_rfl).le

theorem abs_ramp_sub_le (t t' : ℝ) : |ramp t - ramp t'| ≤ 1/2 * |t - t'| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := ramp) (C := 1/2)
    (fun z _ => (hasDerivAt_ramp z).differentiableAt) (fun z _ => by
      rw [(hasDerivAt_ramp z).deriv, Real.norm_eq_abs]; exact abs_rampSlope_le z)
    convex_univ (mem_univ t') (mem_univ t)
  simpa only [Real.norm_eq_abs] using h

/-! ### Scaled one-variable profiles -/

/-- The rising profile: `0` for `v ≤ c - 2/k`, `1` for `v ≥ c + 2/k`. -/
def upProfile (c k v : ℝ) : ℝ := ramp ((v - c) * k)

/-- The window profile: `1` between the two transition intervals, `0` outside. -/
def windowProfile (c₁ c₂ k v : ℝ) : ℝ := ramp ((v - c₁) * k) + ramp ((c₂ - v) * k) - 1

def upSlope (c k v : ℝ) : ℝ := k * rampSlope ((v - c) * k)

def windowSlope (c₁ c₂ k v : ℝ) : ℝ := k * rampSlope ((v - c₁) * k) - k * rampSlope ((c₂ - v) * k)

theorem hasDerivAt_upProfile (c k v : ℝ) : HasDerivAt (upProfile c k) (upSlope c k v) v := by
  have hin : HasDerivAt (fun v : ℝ => (v - c) * k) k v := by
    have h := ((hasDerivAt_id' v).sub_const c).mul_const k
    rwa [one_mul] at h
  have h : HasDerivAt (upProfile c k) (rampSlope ((v - c) * k) * k) v :=
    (hasDerivAt_ramp ((v - c) * k)).comp v hin
  rw [mul_comm] at h
  exact h

theorem hasDerivAt_windowProfile (c₁ c₂ k v : ℝ) :
    HasDerivAt (windowProfile c₁ c₂ k) (windowSlope c₁ c₂ k v) v := by
  have hin₁ : HasDerivAt (fun v : ℝ => (v - c₁) * k) k v := by
    have h := ((hasDerivAt_id' v).sub_const c₁).mul_const k
    rwa [one_mul] at h
  have hin₂ : HasDerivAt (fun v : ℝ => (c₂ - v) * k) (-k) v := by
    have h := ((hasDerivAt_id' v).const_sub c₂).mul_const k
    rwa [neg_one_mul] at h
  have h₁ := (hasDerivAt_ramp ((v - c₁) * k)).comp v hin₁
  have h₂ := (hasDerivAt_ramp ((c₂ - v) * k)).comp v hin₂
  have h : HasDerivAt (windowProfile c₁ c₂ k)
      (rampSlope ((v - c₁) * k) * k + rampSlope ((c₂ - v) * k) * -k) v := (h₁.add h₂).sub_const 1
  have he : rampSlope ((v - c₁) * k) * k + rampSlope ((c₂ - v) * k) * -k = windowSlope c₁ c₂ k v := by
    unfold windowSlope; ring
  rw [he] at h
  exact h

theorem contDiff_upProfile (c k : ℝ) : ContDiff ℝ ∞ (upProfile c k) :=
  contDiff_ramp.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem contDiff_windowProfile (c₁ c₂ k : ℝ) : ContDiff ℝ ∞ (windowProfile c₁ c₂ k) :=
  ((contDiff_ramp.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).add
    (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))).sub contDiff_const

section Bounds
variable {k : ℝ} (hk : 0 ≤ k) (c c₁ c₂ : ℝ)
include hk

theorem abs_upSlope_le (v : ℝ) : |upSlope c k v| ≤ k := by
  rw [upSlope, abs_mul, abs_of_nonneg hk]
  nlinarith [abs_rampSlope_le ((v - c) * k), abs_nonneg (rampSlope ((v - c) * k))]

theorem abs_upSlope_sub_le (v v' : ℝ) : |upSlope c k v - upSlope c k v'| ≤ 4 * k ^ 2 * |v - v'| := by
  have h := abs_rampSlope_sub_le ((v - c) * k) ((v' - c) * k)
  have he : (v - c) * k - (v' - c) * k = (v - v') * k := by ring
  rw [he, abs_mul, abs_of_nonneg hk] at h
  have hform : upSlope c k v - upSlope c k v' =
      k * (rampSlope ((v - c) * k) - rampSlope ((v' - c) * k)) := by unfold upSlope; ring
  rw [hform, abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ k * (4 * (|v - v'| * k)) := mul_le_mul_of_nonneg_left h hk
    _ = 4 * k ^ 2 * |v - v'| := by ring

theorem abs_upProfile_sub_le (v v' : ℝ) : |upProfile c k v - upProfile c k v'| ≤ k * |v - v'| := by
  have h := abs_ramp_sub_le ((v - c) * k) ((v' - c) * k)
  have he : (v - c) * k - (v' - c) * k = (v - v') * k := by ring
  rw [he, abs_mul, abs_of_nonneg hk] at h
  unfold upProfile
  nlinarith [abs_nonneg (v - v'), mul_nonneg (abs_nonneg (v - v')) hk]

theorem abs_windowSlope_le (v : ℝ) : |windowSlope c₁ c₂ k v| ≤ k := by
  have h₁ := rampSlope_nonneg ((v - c₁) * k)
  have h₂ := rampSlope_nonneg ((c₂ - v) * k)
  have u₁ := rampSlope_le ((v - c₁) * k)
  have u₂ := rampSlope_le ((c₂ - v) * k)
  unfold windowSlope
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_windowSlope_sub_le (v v' : ℝ) :
    |windowSlope c₁ c₂ k v - windowSlope c₁ c₂ k v'| ≤ 8 * k ^ 2 * |v - v'| := by
  have h₁ := abs_rampSlope_sub_le ((v - c₁) * k) ((v' - c₁) * k)
  have h₂ := abs_rampSlope_sub_le ((c₂ - v) * k) ((c₂ - v') * k)
  have e₁ : (v - c₁) * k - (v' - c₁) * k = (v - v') * k := by ring
  have e₂ : (c₂ - v) * k - (c₂ - v') * k = -((v - v') * k) := by ring
  rw [e₁, abs_mul, abs_of_nonneg hk] at h₁
  rw [e₂, abs_neg, abs_mul, abs_of_nonneg hk] at h₂
  have hform : windowSlope c₁ c₂ k v - windowSlope c₁ c₂ k v' =
      k * (rampSlope ((v - c₁) * k) - rampSlope ((v' - c₁) * k)) -
        k * (rampSlope ((c₂ - v) * k) - rampSlope ((c₂ - v') * k)) := by unfold windowSlope; ring
  rw [hform]
  have htri := abs_sub (k * (rampSlope ((v - c₁) * k) - rampSlope ((v' - c₁) * k)))
    (k * (rampSlope ((c₂ - v) * k) - rampSlope ((c₂ - v') * k)))
  rw [abs_mul, abs_mul, abs_of_nonneg hk] at htri
  have b₁ := mul_le_mul_of_nonneg_left h₁ hk
  have b₂ := mul_le_mul_of_nonneg_left h₂ hk
  calc
    _ ≤ k * (4 * (|v - v'| * k)) + k * (4 * (|v - v'| * k)) := by linarith
    _ = 8 * k ^ 2 * |v - v'| := by ring

theorem abs_windowProfile_sub_le (v v' : ℝ) :
    |windowProfile c₁ c₂ k v - windowProfile c₁ c₂ k v'| ≤ k * |v - v'| := by
  have h₁ := abs_ramp_sub_le ((v - c₁) * k) ((v' - c₁) * k)
  have h₂ := abs_ramp_sub_le ((c₂ - v) * k) ((c₂ - v') * k)
  have e₁ : (v - c₁) * k - (v' - c₁) * k = (v - v') * k := by ring
  have e₂ : (c₂ - v) * k - (c₂ - v') * k = -((v - v') * k) := by ring
  rw [e₁, abs_mul, abs_of_nonneg hk] at h₁
  rw [e₂, abs_neg, abs_mul, abs_of_nonneg hk] at h₂
  have hform : windowProfile c₁ c₂ k v - windowProfile c₁ c₂ k v' =
      (ramp ((v - c₁) * k) - ramp ((v' - c₁) * k)) + (ramp ((c₂ - v) * k) - ramp ((c₂ - v') * k)) := by
    unfold windowProfile; ring
  rw [hform]
  have htri := abs_add_le (ramp ((v - c₁) * k) - ramp ((v' - c₁) * k))
    (ramp ((c₂ - v) * k) - ramp ((c₂ - v') * k))
  calc
    _ ≤ 1/2 * (|v - v'| * k) + 1/2 * (|v - v'| * k) := by linarith
    _ = k * |v - v'| := by ring

end Bounds

/-! ### Scalar functions with Lipschitz differential -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth scalar function, globally `L`-Lipschitz, whose differential is
`M`-Lipschitz on `A`. -/
structure C11 (φ : E → ℝ) (A : Set E) (L M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : 0 ≤ L
  lip : ∀ z z', |φ z - φ z'| ≤ L * dist z z'
  dlip : ∀ z ∈ A, ∀ z' ∈ A, ‖fderiv ℝ φ z - fderiv ℝ φ z'‖ ≤ M * dist z z'

namespace C11
variable {φ ψ : E → ℝ} {A : Set E} {L M L₁ M₁ L₂ M₂ : ℝ}

theorem hasFDerivAt (h : C11 φ A L M) (z : E) : HasFDerivAt φ (fderiv ℝ φ z) z :=
  (h.smooth.differentiable (by simp) z).hasFDerivAt

theorem norm_fderiv_le (h : C11 φ A L M) (z : E) : ‖fderiv ℝ φ z‖ ≤ L :=
  norm_fderiv_le_of_lipschitz ℝ (C := ⟨L, h.nonneg⟩) (LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]; exact h.lip x y)

theorem mono (h : C11 φ A L M) {B : Set E} (hB : B ⊆ A) : C11 φ B L M :=
  ⟨h.smooth, h.nonneg, h.lip, fun z hz z' hz' => h.dlip z (hB hz) z' (hB hz')⟩

theorem weaken (h : C11 φ A L M) {L' M' : ℝ} (hL : L ≤ L') (hM : M ≤ M') : C11 φ A L' M' :=
  ⟨h.smooth, h.nonneg.trans hL, fun z z' => (h.lip z z').trans
      (mul_le_mul_of_nonneg_right hL dist_nonneg),
    fun z hz z' hz' => (h.dlip z hz z' hz').trans (mul_le_mul_of_nonneg_right hM dist_nonneg)⟩

/-- Composition with a one-variable profile whose slope is bounded and Lipschitz. -/
theorem comp_profile {g : E → ℝ} {Γ : ℝ} (hg : C11 g A 1 Γ) {P P' : ℝ → ℝ}
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ t, HasDerivAt P (P' t) t) {p₁ p₂ : ℝ}
    (hp₁ : ∀ t, |P' t| ≤ p₁) (hp₂ : ∀ t t', |P' t - P' t'| ≤ p₂ * |t - t'|)
    (hPlip : ∀ t t', |P t - P t'| ≤ p₁ * |t - t'|) :
    C11 (fun z => P (g z)) A p₁ (p₂ + p₁ * Γ) := by
  have hp₁0 : 0 ≤ p₁ := (abs_nonneg _).trans (hp₁ 0)
  have hp₂0 : 0 ≤ p₂ := by
    have h := hp₂ 0 1
    simp only [zero_sub, abs_neg, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hder : ∀ z, fderiv ℝ (fun z => P (g z)) z = P' (g z) • fderiv ℝ g z := fun z =>
    ((hP (g z)).comp_hasFDerivAt z (hg.hasFDerivAt z)).fderiv
  refine ⟨hPs.comp hg.smooth, hp₁0, fun z z' => ?_, fun z hz z' hz' => ?_⟩
  · have h := hg.lip z z'
    rw [one_mul] at h
    exact (hPlip (g z) (g z')).trans (mul_le_mul_of_nonneg_left h hp₁0)
  · rw [hder z, hder z']
    have hsplit : P' (g z) • fderiv ℝ g z - P' (g z') • fderiv ℝ g z' =
        (P' (g z) - P' (g z')) • fderiv ℝ g z + P' (g z') • (fderiv ℝ g z - fderiv ℝ g z') := by
      module
    have hgl := hg.lip z z'
    rw [one_mul] at hgl
    have hd := hg.dlip z hz z' hz'
    have hn := hg.norm_fderiv_le z
    have a₁ : |P' (g z) - P' (g z')| ≤ p₂ * dist z z' :=
      (hp₂ (g z) (g z')).trans (mul_le_mul_of_nonneg_left hgl hp₂0)
    rw [hsplit]
    calc
      _ ≤ ‖(P' (g z) - P' (g z')) • fderiv ℝ g z‖ + ‖P' (g z') • (fderiv ℝ g z - fderiv ℝ g z')‖ :=
        norm_add_le _ _
      _ ≤ (p₂ * dist z z') * 1 + p₁ * (Γ * dist z z') := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul a₁ hn (norm_nonneg _) (by positivity))
          (mul_le_mul (hp₁ _) hd (norm_nonneg _) hp₁0)
      _ = (p₂ + p₁ * Γ) * dist z z' := by ring

/-- Products of two functions bounded by one. -/
theorem mul (h₁ : C11 φ A L₁ M₁) (h₂ : C11 ψ A L₂ M₂) (b₁ : ∀ z, |φ z| ≤ 1) (b₂ : ∀ z, |ψ z| ≤ 1) :
    C11 (fun z => φ z * ψ z) A (L₁ + L₂) (M₁ + M₂ + 2 * L₁ * L₂) := by
  have hder : ∀ z, fderiv ℝ (fun z => φ z * ψ z) z = φ z • fderiv ℝ ψ z + ψ z • fderiv ℝ φ z :=
    fun z => ((h₁.hasFDerivAt z).mul (h₂.hasFDerivAt z)).fderiv
  refine ⟨h₁.smooth.mul h₂.smooth, add_nonneg h₁.nonneg h₂.nonneg, fun z z' => ?_,
    fun z hz z' hz' => ?_⟩
  · have hform : φ z * ψ z - φ z' * ψ z' = (φ z - φ z') * ψ z + φ z' * (ψ z - ψ z') := by ring
    rw [hform]
    have l₁ := h₁.lip z z'
    have l₂ := h₂.lip z z'
    calc
      _ ≤ |(φ z - φ z') * ψ z| + |φ z' * (ψ z - ψ z')| := abs_add_le _ _
      _ ≤ (L₁ * dist z z') * 1 + 1 * (L₂ * dist z z') := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul l₁ (b₂ z) (abs_nonneg _) (by have := h₁.nonneg; positivity))
          (mul_le_mul (b₁ z') l₂ (abs_nonneg _) zero_le_one)
      _ = (L₁ + L₂) * dist z z' := by ring
  · rw [hder z, hder z']
    have hsplit : φ z • fderiv ℝ ψ z + ψ z • fderiv ℝ φ z -
          (φ z' • fderiv ℝ ψ z' + ψ z' • fderiv ℝ φ z') =
        φ z • (fderiv ℝ ψ z - fderiv ℝ ψ z') + (φ z - φ z') • fderiv ℝ ψ z' +
          (ψ z • (fderiv ℝ φ z - fderiv ℝ φ z') + (ψ z - ψ z') • fderiv ℝ φ z') := by
      module
    have l₁ := h₁.lip z z'
    have l₂ := h₂.lip z z'
    have d₁ := h₁.dlip z hz z' hz'
    have d₂ := h₂.dlip z hz z' hz'
    have n₁ := h₁.norm_fderiv_le z'
    have n₂ := h₂.norm_fderiv_le z'
    have hL₁ := h₁.nonneg
    have hL₂ := h₂.nonneg
    rw [hsplit]
    calc
      _ ≤ ‖φ z • (fderiv ℝ ψ z - fderiv ℝ ψ z') + (φ z - φ z') • fderiv ℝ ψ z'‖ +
          ‖ψ z • (fderiv ℝ φ z - fderiv ℝ φ z') + (ψ z - ψ z') • fderiv ℝ φ z'‖ := norm_add_le _ _
      _ ≤ (‖φ z • (fderiv ℝ ψ z - fderiv ℝ ψ z')‖ + ‖(φ z - φ z') • fderiv ℝ ψ z'‖) +
          (‖ψ z • (fderiv ℝ φ z - fderiv ℝ φ z')‖ + ‖(ψ z - ψ z') • fderiv ℝ φ z'‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (1 * (M₂ * dist z z') + (L₁ * dist z z') * L₂) +
          (1 * (M₁ * dist z z') + (L₂ * dist z z') * L₁) := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add
          (add_le_add (mul_le_mul (b₁ z) d₂ (norm_nonneg _) zero_le_one)
            (mul_le_mul l₁ n₂ (norm_nonneg _) (by positivity)))
          (add_le_add (mul_le_mul (b₂ z) d₁ (norm_nonneg _) zero_le_one)
            (mul_le_mul l₂ n₁ (norm_nonneg _) (by positivity)))
      _ = (M₁ + M₂ + 2 * L₁ * L₂) * dist z z' := by ring

end C11

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasDerivAt_ramp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.abs_rampSlope_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ramp_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ramp_of_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.abs_ramp_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasDerivAt_windowProfile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.abs_windowSlope_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.C11.comp_profile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.C11.mul] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
