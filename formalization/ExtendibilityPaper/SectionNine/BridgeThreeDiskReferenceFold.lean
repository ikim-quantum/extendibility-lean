import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-! The fold of a half ball onto a ball.

Fix a unit vector `p`. A point `v` has the axial coordinate `u = ⟪p, v⟫`
and the profile `q = u + i ρ`, where `ρ` is the distance from the axis. The
half ball `u ≥ 0` of the closed unit ball has a corner of angle `π / 2`
along the rim `u = 0`, `‖v‖ = 1`, where its flat face meets the sphere.

The fold is the rational map which in every plane through the axis is

  `F q = (q ^ 2 + 2 q - 1) / (1 + 2 q - q ^ 2)`.

It is smooth near the half ball and maps it bijectively onto the closed
unit ball. The flat face goes onto the closed hemisphere `u ≤ 0` and the
spherical part onto the closed hemisphere `u ≥ 0`. In the coordinate
`c q = (q - i) / (q + i)`, in which the unit disk is a half plane and the
half disk a quadrant, the fold is `c (F q) = i (c q) ^ 2`. Thus it opens the
corner by a complex square in each plane through the axis, and its
differential is injective at every point of the half ball off the rim.

The fold commutes with every linear isometry fixing `p`. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! The profile map in the complex plane. -/

/-- Numerator of the profile of the fold. -/
def profNum (q : ℂ) : ℂ := q^2+2*q-1

/-- Denominator of the profile of the fold. -/
def profDen (q : ℂ) : ℂ := 1+2*q-q^2

/-- The denominator of the fold in the axial coordinate `u` and the squared
norm `n`. It is the squared modulus of `profDen`. -/
def den (u n : ℝ) : ℝ := (n+1)^2+4*u*(1-u)*(n+1)+4*n*(1-u)^2

theorem den_eq (u n : ℝ) : den u n=(1+2*u-2*u^2+n)^2+4*(n-u^2)*(1-u)^2 := by
  unfold den
  ring

theorem den_nonneg {u n : ℝ} (h : u^2 ≤ n) : 0 ≤ den u n := by
  rw [den_eq]
  have : 0 ≤ (n-u^2)*(1-u)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [sq_nonneg (1+2*u-2*u^2+n)]

theorem one_le_den {u n : ℝ} (hu : 0 ≤ u) (h : u^2 ≤ n) (hn : n ≤ 1) : 1 ≤ den u n := by
  have u1 : u ≤ 1 := by nlinarith
  have n0 : 0 ≤ n := (sq_nonneg u).trans h
  unfold den
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0:ℝ) ≤ 1-u)) (by linarith : (0:ℝ) ≤ n+1),
    mul_nonneg n0 (sq_nonneg (1-u))]

/-- The profile equation: the value of the fold times the denominator is
the numerator. -/
theorem profile_equation (u ρ : ℝ) :
    ((⟨4*u^2-(1-(u^2+ρ^2))^2,4*ρ*(u^2+ρ^2+1)⟩ : ℂ))*profDen ⟨u,ρ⟩=
      (den u (u^2+ρ^2) : ℂ)*profNum ⟨u,ρ⟩ := by
  apply Complex.ext
  · simp [profDen,profNum,den,pow_two]
    ring
  · simp [profDen,profNum,den,pow_two]
    ring

/-- Two points with the same value are equal or exchanged by `q ↦ -1 / q`. -/
theorem profile_fiber (q₁ q₂ : ℂ) :
    profNum q₁*profDen q₂-profNum q₂*profDen q₁=4*(q₁-q₂)*(q₁*q₂+1) := by
  unfold profNum profDen
  ring

theorem profNum_add_profDen (q : ℂ) : profNum q+profDen q=4*q := by
  unfold profNum profDen
  ring

/-- The fold is a complex square in the coordinate `(q - i) / (q + i)`. -/
theorem profNum_sub (q : ℂ) : profNum q-Complex.I*profDen q=(1+Complex.I)*(q-Complex.I)^2 := by
  unfold profNum profDen
  linear_combination (2*q-1-Complex.I) * Complex.I_sq

theorem profNum_add (q : ℂ) : profNum q+Complex.I*profDen q=(1-Complex.I)*(q+Complex.I)^2 := by
  unfold profNum profDen
  linear_combination (2*q-1+Complex.I) * Complex.I_sq

/-- The fold in the coordinate `c q = (q - i) / (q + i)`: `c (F q) = i (c q) ^ 2`,
cleared of denominators. Here `w` is the value `F q`. -/
theorem cayley_square {q w : ℂ} (h : w*profDen q=profNum q) :
    (w-Complex.I)*(q+Complex.I)^2=Complex.I*(q-Complex.I)^2*(w+Complex.I) ∨ profDen q=0 := by
  by_cases hD : profDen q=0
  · exact Or.inr hD
  left
  have e₁ : (w-Complex.I)*profDen q=(1+Complex.I)*(q-Complex.I)^2 := by
    rw [←profNum_sub,sub_mul,h]
  have e₂ : (w+Complex.I)*profDen q=(1-Complex.I)*(q+Complex.I)^2 := by
    rw [←profNum_add,add_mul,h]
  apply mul_right_cancel₀ hD
  apply mul_left_cancel₀ (show (1-Complex.I) ≠ 0 from fun e => by
    have := congrArg Complex.re e
    simp at this)
  have I2 := Complex.I_sq
  linear_combination ((1-Complex.I)*(q+Complex.I)^2)*e₁-
    ((1-Complex.I)*Complex.I*(q-Complex.I)^2)*e₂+
    ((q-Complex.I)^2*(q+Complex.I)^2*(1-Complex.I))*I2

/-! The fold in an inner product space. -/

/-- Reflection in the hyperplane orthogonal to `p`. -/
def mirror (p v : V) : V := v-(2*⟪p,v⟫_ℝ) • p

/-- The part of `v` orthogonal to `p`. -/
def perp (p v : V) : V := v-⟪p,v⟫_ℝ • p

/-- The denominator of the fold. -/
def foldDen (p v : V) : ℝ := den ⟪p,v⟫_ℝ (‖v‖^2)

/-- The numerator of the fold. -/
def foldNum (p v : V) : V := (1+‖v‖^2) • v+(2*‖v‖^2*(1-⟪p,v⟫_ℝ)) • p

/-- The fold of the half ball `⟪p, v⟫ ≥ 0` onto the unit ball. -/
def fold (p v : V) : V := -p+(4/foldDen p v) • foldNum p v

/-- The closed half ball on the side of `p`. -/
def halfBall (p : V) : Set V := {v | ‖v‖ ≤ 1 ∧ 0 ≤ ⟪p,v⟫_ℝ}

/-- The rim of the half ball. -/
def rim (p : V) : Set V := {v | ‖v‖=1 ∧ ⟪p,v⟫_ℝ=0}

variable {p : V}

theorem inner_perp (hp : ‖p‖=1) (v : V) : ⟪p,perp p v⟫_ℝ=0 := by
  simp [perp,inner_sub_right,real_inner_smul_right,hp]

theorem perp_add (v : V) : perp p v+⟪p,v⟫_ℝ • p=v := by
  unfold perp
  abel

theorem norm_perp_sq (hp : ‖p‖=1) (v : V) : ‖perp p v‖^2=‖v‖^2-⟪p,v⟫_ℝ^2 := by
  rw [perp,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,hp,Real.norm_eq_abs,sq_abs,
    real_inner_comm p v]
  ring

theorem inner_sq_le (hp : ‖p‖=1) (v : V) : ⟪p,v⟫_ℝ^2 ≤ ‖v‖^2 := by
  nlinarith [norm_perp_sq hp v,sq_nonneg ‖perp p v‖]

theorem foldDen_nonneg (hp : ‖p‖=1) (v : V) : 0 ≤ foldDen p v := den_nonneg (inner_sq_le hp v)

theorem one_le_foldDen (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) : 1 ≤ foldDen p v :=
  one_le_den hv.2 (inner_sq_le hp v) (by nlinarith [hv.1,norm_nonneg v])

theorem inner_foldNum (hp : ‖p‖=1) (v : V) :
    ⟪p,foldNum p v⟫_ℝ=(1+‖v‖^2)*⟪p,v⟫_ℝ+2*‖v‖^2*(1-⟪p,v⟫_ℝ) := by
  simp [foldNum,inner_add_right,real_inner_smul_right,hp]

theorem perp_foldNum (hp : ‖p‖=1) (v : V) : perp p (foldNum p v)=(1+‖v‖^2) • perp p v := by
  rw [perp,inner_foldNum hp]
  unfold foldNum perp
  module

theorem norm_foldNum_sq (hp : ‖p‖=1) (v : V) : ‖foldNum p v‖^2=‖v‖^2*foldDen p v := by
  rw [foldNum,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,mul_pow,hp,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_comm p v,
    foldDen,den]
  ring

/-- The axial coordinate of the fold. -/
theorem inner_fold (hp : ‖p‖=1) {v : V} (hD : foldDen p v ≠ 0) :
    ⟪p,fold p v⟫_ℝ=(4*⟪p,v⟫_ℝ^2-(1-‖v‖^2)^2)/foldDen p v := by
  rw [fold,inner_add_right,real_inner_smul_right,inner_foldNum hp,inner_neg_right,
    real_inner_self_eq_norm_sq,hp,eq_div_iff hD]
  have : (4/foldDen p v)*foldDen p v=4 := div_mul_cancel₀ _ hD
  have e : foldDen p v=den ⟪p,v⟫_ℝ (‖v‖^2) := rfl
  unfold den at e
  linear_combination ((1+‖v‖^2)*⟪p,v⟫_ℝ+2*‖v‖^2*(1-⟪p,v⟫_ℝ))*this-e

/-- The fold moves each point in its own plane through the axis. -/
theorem perp_fold (hp : ‖p‖=1) (v : V) :
    perp p (fold p v)=(4*(1+‖v‖^2)/foldDen p v) • perp p v := by
  have lin (a : ℝ) (x y : V) : perp p (x+a • y)=perp p x+a • perp p y := by
    simp only [perp,inner_add_right,real_inner_smul_right]
    module
  have neg : perp p (-p)=0 := by
    simp [perp,inner_neg_right,hp]
  rw [fold,lin,neg,zero_add,perp_foldNum hp,smul_smul]
  congr 1
  ring

/-- The norm of the fold. -/
theorem norm_fold_sq (hp : ‖p‖=1) {v : V} (hD : foldDen p v ≠ 0) :
    ‖fold p v‖^2=1-8*⟪p,v⟫_ℝ*(1-‖v‖^2)/foldDen p v := by
  rw [fold,norm_add_sq_real,norm_neg,hp,inner_neg_left,real_inner_smul_right,inner_foldNum hp,
    norm_smul,mul_pow,norm_foldNum_sq hp,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

/-- The fold maps the half ball into the unit ball. -/
theorem norm_fold_le (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) : ‖fold p v‖ ≤ 1 := by
  have pos : 0 < foldDen p v := lt_of_lt_of_le one_pos (one_le_foldDen hp hv)
  have sq := norm_fold_sq hp pos.ne'
  have : 0 ≤ 8*⟪p,v⟫_ℝ*(1-‖v‖^2)/foldDen p v :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv.2)
      (by nlinarith [hv.1,norm_nonneg v])) pos.le
  have : ‖fold p v‖^2 ≤ 1^2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp this

/-- The profile of a point: the axial coordinate and the distance from the
axis. -/
def profile (p v : V) : ℂ := ⟨⟪p,v⟫_ℝ,‖perp p v‖⟩

theorem profile_sq (hp : ‖p‖=1) (v : V) : ⟪p,v⟫_ℝ^2+‖perp p v‖^2=‖v‖^2 := by
  rw [norm_perp_sq hp]
  ring

/-- The fold is the map `profNum / profDen` on profiles. -/
theorem profile_fold_mul (hp : ‖p‖=1) {v : V} (hD : foldDen p v ≠ 0) :
    profile p (fold p v)*profDen (profile p v)=profNum (profile p v) := by
  have pos : 0 < foldDen p v := lt_of_le_of_ne (foldDen_nonneg hp v) (Ne.symm hD)
  have eq : (⟨4*⟪p,v⟫_ℝ^2-(1-(⟪p,v⟫_ℝ^2+‖perp p v‖^2))^2,
        4*‖perp p v‖*(⟪p,v⟫_ℝ^2+‖perp p v‖^2+1)⟩ : ℂ)*profDen (profile p v)=
      (den ⟪p,v⟫_ℝ (⟪p,v⟫_ℝ^2+‖perp p v‖^2) : ℂ)*profNum (profile p v) :=
    profile_equation ⟪p,v⟫_ℝ ‖perp p v‖
  rw [profile_sq hp] at eq
  have val : profile p (fold p v)=
      ((foldDen p v : ℝ) : ℂ)⁻¹*⟨4*⟪p,v⟫_ℝ^2-(1-‖v‖^2)^2,4*‖perp p v‖*(‖v‖^2+1)⟩ := by
    have inv : ((foldDen p v : ℝ) : ℂ)⁻¹=((foldDen p v)⁻¹ : ℝ) := by push_cast; rfl
    rw [inv]
    apply Complex.ext
    · simp only [profile,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rw [inner_fold hp hD]
      field_simp
    · simp only [profile,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [perp_fold hp,norm_smul,Real.norm_of_nonneg (div_nonneg (by positivity) pos.le)]
      field_simp
      ring
  have ne : ((foldDen p v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  rw [val,mul_assoc,eq]
  change ((foldDen p v : ℝ) : ℂ)⁻¹*(((foldDen p v : ℝ) : ℂ)*_)=_
  rw [←mul_assoc,inv_mul_cancel₀ ne,one_mul]

/-! Bijectivity. -/

/-- The fold is injective on the half ball. -/
theorem fold_injOn (hp : ‖p‖=1) : InjOn (fold p) (halfBall p) := by
  intro v₁ h₁ v₂ h₂ e
  have D₁ : foldDen p v₁ ≠ 0 := (lt_of_lt_of_le one_pos (one_le_foldDen hp h₁)).ne'
  have D₂ : foldDen p v₂ ≠ 0 := (lt_of_lt_of_le one_pos (one_le_foldDen hp h₂)).ne'
  have m₁ := profile_fold_mul hp D₁
  have m₂ := profile_fold_mul hp D₂
  rw [e] at m₁
  have zero : 4*(profile p v₁-profile p v₂)*(profile p v₁*profile p v₂+1)=0 := by
    rw [←profile_fiber,←m₁,←m₂]
    ring
  have s₁ := profile_sq hp v₁
  have s₂ := profile_sq hp v₂
  have n₁ : ‖v₁‖^2 ≤ 1 := by nlinarith [h₁.1,norm_nonneg v₁]
  have n₂ : ‖v₂‖^2 ≤ 1 := by nlinarith [h₂.1,norm_nonneg v₂]
  have same : profile p v₁=profile p v₂ := by
    rcases mul_eq_zero.mp zero with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact sub_eq_zero.mp h
    · have re := congrArg Complex.re h
      have im := congrArg Complex.im h
      simp only [profile,Complex.add_re,Complex.mul_re,Complex.one_re,Complex.zero_re,
        Complex.add_im,Complex.mul_im,Complex.one_im,Complex.zero_im] at re im
      have r₁ := norm_nonneg (perp p v₁)
      have r₂ := norm_nonneg (perp p v₂)
      have u₁ := h₁.2
      have u₂ := h₂.2
      have prod := mul_nonneg u₁ u₂
      have su : (⟪p,v₁⟫_ℝ+⟪p,v₂⟫_ℝ)^2 ≤ 0 := by
        nlinarith [sq_nonneg (‖perp p v₁‖-‖perp p v₂‖)]
      have z : ⟪p,v₁⟫_ℝ+⟪p,v₂⟫_ℝ=0 := by nlinarith [sq_nonneg (⟪p,v₁⟫_ℝ+⟪p,v₂⟫_ℝ)]
      have z₁ : ⟪p,v₁⟫_ℝ=0 := by linarith
      have z₂ : ⟪p,v₂⟫_ℝ=0 := by linarith
      rw [z₁,z₂] at re
      have eqρ : ‖perp p v₁‖=‖perp p v₂‖ := by
        nlinarith [sq_nonneg (‖perp p v₁‖-‖perp p v₂‖)]
      apply Complex.ext
      · change ⟪p,v₁⟫_ℝ=⟪p,v₂⟫_ℝ
        rw [z₁,z₂]
      · exact eqρ
  have eu : ⟪p,v₁⟫_ℝ=⟪p,v₂⟫_ℝ := congrArg Complex.re same
  have eρ : ‖perp p v₁‖=‖perp p v₂‖ := congrArg Complex.im same
  have en : ‖v₁‖^2=‖v₂‖^2 := by rw [←s₁,←s₂,eu,eρ]
  have eD : foldDen p v₁=foldDen p v₂ := by unfold foldDen; rw [eu,en]
  have ep := congrArg (perp p) e
  rw [perp_fold hp,perp_fold hp,eD,en] at ep
  have cpos : 0 < 4*(1+‖v₂‖^2)/foldDen p v₂ :=
    div_pos (by positivity) (lt_of_lt_of_le one_pos (one_le_foldDen hp h₂))
  have ep' : perp p v₁=perp p v₂ := smul_right_injective V cpos.ne' ep
  rw [←perp_add (p:=p) v₁,←perp_add (p:=p) v₂,ep',eu]

theorem normSq_profDen_sub (z : ℂ) :
    Complex.normSq (profDen z)-Complex.normSq (profNum z)=8*z.re*(1-Complex.normSq z) := by
  obtain ⟨a,b⟩ := z
  simp [profDen,profNum,Complex.normSq_apply,pow_two]
  ring

/-- Every point of the closed unit disk other than `-1` is a value of the
profile map on the closed right half disk. -/
theorem exists_profile_preimage {W : ℂ} (hW : Complex.normSq W ≤ 1) (ne : 1+W ≠ 0) :
    ∃ z : ℂ, W*profDen z=profNum z ∧ profDen z ≠ 0 ∧ Complex.normSq z ≤ 1 ∧ 0 ≤ z.re := by
  have root (z : ℂ) (h : (1+W)*(z*z)+2*(1-W)*z+-(1+W)=0) : W*profDen z=profNum z := by
    unfold profDen profNum
    linear_combination (-1:ℂ)*h
  have den_ne (z : ℂ) (h : W*profDen z=profNum z) : profDen z ≠ 0 := by
    intro hD
    have hN : profNum z=0 := by rw [←h,hD,mul_zero]
    have sum := profNum_add_profDen z
    rw [hN,hD,add_zero] at sum
    have z0 : z=0 := by
      rcases mul_eq_zero.mp sum.symm with h | h
      · norm_num at h
      · exact h
    rw [z0] at hD
    simp [profDen] at hD
  have side (z : ℂ) (h : W*profDen z=profNum z) (small : Complex.normSq z<1) : 0 ≤ z.re := by
    have nm : Complex.normSq (profNum z) ≤ Complex.normSq (profDen z) := by
      rw [←h,Complex.normSq_mul]
      exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hW
    have := normSq_profDen_sub z
    by_contra neg
    push Not at neg
    nlinarith [mul_pos_of_neg_of_neg neg (by linarith : Complex.normSq z-1<0)]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1+W) (2*(1-W)) (-(1+W)))
  obtain ⟨q,hq⟩ := exists_quadratic_eq_zero ne ⟨s,hs⟩
  have q0 : q ≠ 0 := by
    intro h
    rw [h] at hq
    simp only [mul_zero,add_zero,zero_add,neg_eq_zero] at hq
    exact ne hq
  have other : (1+W)*((-q⁻¹)*(-q⁻¹))+2*(1-W)*(-q⁻¹)+-(1+W)=0 := by
    field_simp
    linear_combination (-1:ℂ)*hq
  have nq : Complex.normSq (-q⁻¹)=(Complex.normSq q)⁻¹ := by
    rw [Complex.normSq_neg,Complex.normSq_inv]
  have pos : 0 < Complex.normSq q := Complex.normSq_pos.mpr q0
  rcases lt_trichotomy (Complex.normSq q) 1 with lt | eq | gt
  · exact ⟨q,root q hq,den_ne q (root q hq),lt.le,side q (root q hq) lt⟩
  · by_cases hre : 0 ≤ q.re
    · exact ⟨q,root q hq,den_ne q (root q hq),eq.le,hre⟩
    · refine ⟨-q⁻¹,root _ other,den_ne _ (root _ other),by rw [nq,eq,inv_one],?_⟩
      rw [Complex.neg_re,Complex.inv_re,eq,div_one]
      push Not at hre
      linarith
  · have small : Complex.normSq (-q⁻¹)<1 := by
      rw [nq]
      exact inv_lt_one_of_one_lt₀ gt
    exact ⟨-q⁻¹,root _ other,den_ne _ (root _ other),small.le,side _ (root _ other) small⟩

theorem fold_zero : fold p 0=-p := by
  simp [fold,foldNum]

/-- The fold maps the half ball onto the unit ball. -/
theorem fold_surjOn (hp : ‖p‖=1) : SurjOn (fold p) (halfBall p) (closedBall 0 1) := by
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have sw := profile_sq hp w
  have nW : Complex.normSq (profile p w) ≤ 1 := by
    rw [Complex.normSq_apply]
    change ⟪p,w⟫_ℝ*⟪p,w⟫_ℝ+‖perp p w‖*‖perp p w‖ ≤ 1
    nlinarith [norm_nonneg w]
  by_cases hW : 1+profile p w=0
  · refine ⟨0,⟨by simp,by simp⟩,?_⟩
    have re := congrArg Complex.re hW
    have im := congrArg Complex.im hW
    simp only [profile,Complex.add_re,Complex.one_re,Complex.zero_re,Complex.add_im,
      Complex.one_im,Complex.zero_im,zero_add] at re im
    rw [fold_zero,←perp_add (p:=p) w,norm_eq_zero.mp im,
      show ⟪p,w⟫_ℝ=-1 by linarith]
    simp
  · obtain ⟨z,hz,hD,nz,rz⟩ := exists_profile_preimage nW hW
    obtain ⟨u,ρ⟩ := z
    rw [Complex.normSq_apply] at nz
    change u*u+ρ*ρ ≤ 1 at nz
    change 0 ≤ u at rz
    have n1 : u^2+ρ^2 ≤ 1 := by nlinarith
    have Dpos : 1 ≤ den u (u^2+ρ^2) := one_le_den rz (by nlinarith [sq_nonneg ρ]) n1
    -- The value in terms of the real formulas.
    have val : ((den u (u^2+ρ^2) : ℝ) : ℂ)*profile p w=
        ⟨4*u^2-(1-(u^2+ρ^2))^2,4*ρ*(u^2+ρ^2+1)⟩ := by
      apply mul_right_cancel₀ hD
      rw [profile_equation,mul_assoc,hz]
    have re := congrArg Complex.re val
    have im := congrArg Complex.im val
    simp only [profile,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,add_zero] at re im
    have y0 := norm_nonneg (perp p w)
    have ρ0 : 0 ≤ ρ := by
      by_contra neg
      push Not at neg
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ den u (u^2+ρ^2)) y0,
        mul_pos_of_neg_of_neg neg (by nlinarith [sq_nonneg u,sq_nonneg ρ] : -(u^2+ρ^2+1)<0)]
    let v : V := u • p+(ρ/‖perp p w‖) • perp p w
    have iv : ⟪p,v⟫_ℝ=u := by
      simp [v,inner_add_right,real_inner_smul_right,inner_perp hp,hp]
    have pv : perp p v=(ρ/‖perp p w‖) • perp p w := by
      rw [perp,iv]
      simp [v]
    have nρ : ‖perp p v‖=ρ := by
      rw [pv,norm_smul,Real.norm_of_nonneg (div_nonneg ρ0 y0)]
      by_cases hy : ‖perp p w‖=0
      · rw [hy,mul_zero]
        rw [hy,mul_zero] at im
        have : 0 < u^2+ρ^2+1 := by positivity
        nlinarith
      · exact div_mul_cancel₀ _ hy
    have nv : ‖v‖^2=u^2+ρ^2 := by rw [←profile_sq hp v,iv,nρ]
    have mem : v∈halfBall p := by
      refine ⟨?_,by rw [iv]; exact rz⟩
      have : ‖v‖^2 ≤ 1^2 := by rw [nv]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp this
    have fD : foldDen p v=den u (u^2+ρ^2) := by unfold foldDen; rw [iv,nv]
    have fne : foldDen p v ≠ 0 := by rw [fD]; linarith
    refine ⟨v,mem,?_⟩
    rw [←perp_add (p:=p) (fold p v),←perp_add (p:=p) w,inner_fold hp fne,perp_fold hp,pv,fD,
      iv,nv,smul_smul]
    congr 1
    · by_cases hy : ‖perp p w‖=0
      · rw [norm_eq_zero.mp hy,smul_zero]
      · have : 4*(1+(u^2+ρ^2))/den u (u^2+ρ^2)*(ρ/‖perp p w‖)=1 := by
          have dne : den u (u^2+ρ^2) ≠ 0 := by linarith
          field_simp
          linarith
        rw [this,one_smul]
    · congr 1
      have dne : den u (u^2+ρ^2) ≠ 0 := by linarith
      rw [div_eq_iff dne]
      linarith

/-- The fold is a bijection of the half ball onto the unit ball. -/
theorem fold_bijOn (hp : ‖p‖=1) : BijOn (fold p) (halfBall p) (closedBall 0 1) :=
  ⟨fun _ hv => mem_closedBall_zero_iff.mpr (norm_fold_le hp hv),fold_injOn hp,fold_surjOn hp⟩

/-! The faces. -/

/-- The value of the fold is on the unit sphere exactly on the flat face
and on the spherical part of the half ball. -/
theorem norm_fold_eq_one_iff (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    ‖fold p v‖=1 ↔ ⟪p,v⟫_ℝ=0 ∨ ‖v‖=1 := by
  have pos : 0 < foldDen p v := lt_of_lt_of_le one_pos (one_le_foldDen hp hv)
  have sq := norm_fold_sq hp pos.ne'
  constructor
  · intro h
    rw [h,one_pow] at sq
    have z : 8*⟪p,v⟫_ℝ*(1-‖v‖^2)/foldDen p v=0 := by linarith
    rcases div_eq_zero_iff.mp z with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left
        linarith
      · right
        have : ‖v‖^2=1^2 := by linarith
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this
    · exact absurd h pos.ne'
  · intro h
    have z : 8*⟪p,v⟫_ℝ*(1-‖v‖^2)/foldDen p v=0 := by
      rcases h with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    have : ‖fold p v‖^2=1^2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this

/-- The flat face is folded into the hemisphere away from `p`. -/
theorem inner_fold_nonpos (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) (face : ⟪p,v⟫_ℝ=0) :
    ⟪p,fold p v⟫_ℝ ≤ 0 := by
  have pos : 0 < foldDen p v := lt_of_lt_of_le one_pos (one_le_foldDen hp hv)
  rw [inner_fold hp pos.ne',face]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (1-‖v‖^2)]) pos.le

/-- The spherical part is folded into the hemisphere of `p`. -/
theorem inner_fold_nonneg (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) (sphere : ‖v‖=1) :
    0 ≤ ⟪p,fold p v⟫_ℝ := by
  have pos : 0 < foldDen p v := lt_of_lt_of_le one_pos (one_le_foldDen hp hv)
  rw [inner_fold hp pos.ne',sphere]
  exact div_nonneg (by nlinarith [sq_nonneg ⟪p,v⟫_ℝ]) pos.le

/-- The rim is the preimage of the rim. -/
theorem fold_mem_rim_iff (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    fold p v∈rim p ↔ v∈rim p := by
  have pos : 0 < foldDen p v := lt_of_lt_of_le one_pos (one_le_foldDen hp hv)
  constructor
  · rintro ⟨n1,u0⟩
    rw [inner_fold hp pos.ne',div_eq_zero_iff] at u0
    have num : 4*⟪p,v⟫_ℝ^2-(1-‖v‖^2)^2=0 := u0.resolve_right pos.ne'
    rcases (norm_fold_eq_one_iff hp hv).mp n1 with h | h
    · rw [h] at num
      have : (1-‖v‖^2)^2=0 := by linarith
      have : ‖v‖^2=1^2 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this,h⟩
    · rw [h] at num
      have : ⟪p,v⟫_ℝ^2=0 := by linarith
      exact ⟨h,pow_eq_zero_iff (two_ne_zero) |>.mp this⟩
  · rintro ⟨n1,u0⟩
    refine ⟨(norm_fold_eq_one_iff hp hv).mpr (Or.inl u0),?_⟩
    rw [inner_fold hp pos.ne',u0,n1]
    simp

/-- The flat face is folded onto the closed hemisphere away from `p`. -/
theorem fold_image_face (hp : ‖p‖=1) :
    fold p '' {v | ‖v‖ ≤ 1 ∧ ⟪p,v⟫_ℝ=0}={w | ‖w‖=1 ∧ ⟪p,w⟫_ℝ ≤ 0} := by
  apply Subset.antisymm
  · rintro _ ⟨v,⟨n,u0⟩,rfl⟩
    have hv : v∈halfBall p := ⟨n,u0.ge⟩
    exact ⟨(norm_fold_eq_one_iff hp hv).mpr (Or.inl u0),inner_fold_nonpos hp hv u0⟩
  · rintro w ⟨n1,neg⟩
    obtain ⟨v,hv,rfl⟩ := fold_surjOn hp (mem_closedBall_zero_iff.mpr n1.le)
    refine ⟨v,⟨hv.1,?_⟩,rfl⟩
    rcases (norm_fold_eq_one_iff hp hv).mp n1 with h | h
    · exact h
    · have nonneg := inner_fold_nonneg hp hv h
      exact ((fold_mem_rim_iff hp hv).mp ⟨n1,le_antisymm neg nonneg⟩).2

/-- The spherical part is folded onto the closed hemisphere of `p`. -/
theorem fold_image_sphere (hp : ‖p‖=1) :
    fold p '' {v | ‖v‖=1 ∧ 0 ≤ ⟪p,v⟫_ℝ}={w | ‖w‖=1 ∧ 0 ≤ ⟪p,w⟫_ℝ} := by
  apply Subset.antisymm
  · rintro _ ⟨v,⟨n,u0⟩,rfl⟩
    have hv : v∈halfBall p := ⟨n.le,u0⟩
    exact ⟨(norm_fold_eq_one_iff hp hv).mpr (Or.inr n),inner_fold_nonneg hp hv n⟩
  · rintro w ⟨n1,pos⟩
    obtain ⟨v,hv,rfl⟩ := fold_surjOn hp (mem_closedBall_zero_iff.mpr n1.le)
    refine ⟨v,⟨?_,hv.2⟩,rfl⟩
    rcases (norm_fold_eq_one_iff hp hv).mp n1 with h | h
    · have nonpos := inner_fold_nonpos hp hv h
      exact ((fold_mem_rim_iff hp hv).mp ⟨n1,le_antisymm nonpos pos⟩).1
    · exact h

/-! Smoothness and symmetry. -/

theorem contDiff_foldDen : ContDiff ℝ ∞ (foldDen p) := by
  have n : ContDiff ℝ ∞ fun v : V => ‖v‖^2 := contDiff_norm_sq ℝ
  have u : ContDiff ℝ ∞ fun v : V => ⟪p,v⟫_ℝ := contDiff_const.inner ℝ contDiff_id
  unfold foldDen den
  fun_prop

theorem contDiff_foldNum : ContDiff ℝ ∞ (foldNum p) := by
  have n : ContDiff ℝ ∞ fun v : V => ‖v‖^2 := contDiff_norm_sq ℝ
  have u : ContDiff ℝ ∞ fun v : V => ⟪p,v⟫_ℝ := contDiff_const.inner ℝ contDiff_id
  unfold foldNum
  fun_prop

/-- The fold is smooth wherever its denominator does not vanish, in
particular near the half ball. -/
theorem contDiffAt_fold {v : V} (hD : foldDen p v ≠ 0) : ContDiffAt ℝ ∞ (fold p) v :=
  contDiffAt_const.add
    ((contDiffAt_const.div contDiff_foldDen.contDiffAt hD).smul contDiff_foldNum.contDiffAt)

theorem contDiffAt_fold_of_mem (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    ContDiffAt ℝ ∞ (fold p) v :=
  contDiffAt_fold (lt_of_lt_of_le one_pos (one_le_foldDen hp hv)).ne'

/-- The fold commutes with the linear isometries fixing the axis. -/
theorem fold_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) : fold p (R v)=R (fold p v) := by
  have iu : ⟪p,R v⟫_ℝ=⟪p,v⟫_ℝ := by
    conv_lhs => rw [←hR]
    exact R.inner_map_map p v
  have nv : ‖R v‖=‖v‖ := R.norm_map v
  simp only [fold,foldDen,foldNum,iu,nv,map_add,map_neg,map_smul,hR]

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
