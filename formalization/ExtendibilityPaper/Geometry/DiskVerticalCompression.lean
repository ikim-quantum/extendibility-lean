import ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A source-supported smooth compression across a hyperplane

A radial bump translation is small enough to be a diffeomorphism. A finite
number of these translations moves every point on the wrong side of the
hyperplane strictly across it, provided those wrong-side points lie in the
inner ball. Points already on the desired side never return. Every time slice
fixes the full exterior of the outer ball.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal

namespace ExtendibilityPaper.Geometry.DiskVerticalCompression
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A literal radial smooth cutoff, with its plateau and support radii explicit. -/
def cutoff (r₀ r₁ : ℝ) (x : E) : ℝ :=
  1-Real.smoothTransition ((‖x‖^2-r₀^2)/(r₁^2-r₀^2))

omit [InnerProductSpace ℝ E] in
theorem cutoff_nonneg (r₀ r₁ : ℝ) (x : E) : 0≤cutoff r₀ r₁ x := by
  unfold cutoff
  linarith [Real.smoothTransition.le_one ((‖x‖^2-r₀^2)/(r₁^2-r₀^2))]

omit [InnerProductSpace ℝ E] in
theorem cutoff_le_one (r₀ r₁ : ℝ) (x : E) : cutoff r₀ r₁ x≤1 := by
  unfold cutoff
  linarith [Real.smoothTransition.nonneg ((‖x‖^2-r₀^2)/(r₁^2-r₀^2))]

omit [InnerProductSpace ℝ E] in
theorem cutoff_inner {r₀ r₁ : ℝ} (hr₀ : 0<r₀) (hr : r₀<r₁)
    {x : E} (hx : ‖x‖≤r₀) : cutoff r₀ r₁ x=1 := by
  have hden : 0<r₁^2-r₀^2 := by nlinarith
  have hnum : ‖x‖^2-r₀^2≤0 := by nlinarith [norm_nonneg x]
  simp [cutoff,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]

omit [InnerProductSpace ℝ E] in
theorem cutoff_outer {r₀ r₁ : ℝ} (hr₀ : 0<r₀) (hr : r₀<r₁)
    {x : E} (hx : r₁≤‖x‖) : cutoff r₀ r₁ x=0 := by
  have hden : 0<r₁^2-r₀^2 := by nlinarith
  have hratio : 1≤(‖x‖^2-r₀^2)/(r₁^2-r₀^2) :=
    (le_div_iff₀ hden).mpr (by nlinarith [norm_nonneg x])
  simp [cutoff,Real.smoothTransition.one_of_one_le hratio]

theorem contDiff_cutoff (r₀ r₁ : ℝ) : ContDiff ℝ ∞ (cutoff (E:=E) r₀ r₁) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

theorem cutoff_hasCompactSupport [FiniteDimensional ℝ E] {r₀ r₁ : ℝ} (hr₀ : 0<r₀) (hr : r₀<r₁) :
    HasCompactSupport (cutoff (E:=E) r₀ r₁) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r₁)
  intro x hx
  by_contra h
  apply hx
  apply cutoff_outer hr₀ hr
  have hx : r₁<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using h
  exact hx.le

/-- One downward step along the specified unit vector. -/
def step (χ : E→ℝ) (η : ℝ) (e x : E) : E := x-(η*χ x) • e

@[simp] theorem inner_step (χ : E→ℝ) (η : ℝ) {e : E} (he : ‖e‖=1) (x : E) :
    inner ℝ e (step χ η e x)=inner ℝ e x-η*χ x := by
  simp [step,inner_sub_right,inner_smul_right,he]

theorem inner_step_le (χ : E→ℝ) {η : ℝ} (hη : 0≤η) (hχ : ∀x,0≤χ x)
    {e : E} (he : ‖e‖=1) (x : E) : inner ℝ e (step χ η e x)≤ inner ℝ e x := by
  rw [inner_step χ η he]
  exact sub_le_self _ (mul_nonneg hη (hχ x))

/-- As long as the new point has not crossed the hyperplane, its norm decreases. -/
theorem norm_step_le_of_nonneg (χ : E→ℝ) {η : ℝ} (hη : 0≤η)
    (hχ : ∀x,0≤χ x) {e x : E} (he : ‖e‖=1)
    (hx : 0≤ inner ℝ e (step χ η e x)) : ‖step χ η e x‖≤‖x‖ := by
  have ha : 0≤η*χ x := mul_nonneg hη (hχ x)
  have hcoord : η*χ x≤ inner ℝ e x := by rw [inner_step χ η he] at hx; linarith
  have hsq : ‖step χ η e x‖^2=‖x‖^2-2*(η*χ x)*inner ℝ e x+(η*χ x)^2 := by
    simp only [step,norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,he,mul_one]
    rw [real_inner_comm x e,sq_abs]
    ring
  nlinarith [norm_nonneg (step χ η e x),norm_nonneg x,mul_nonneg ha (sub_nonneg.mpr hcoord)]

/-- If the final iterate is still nonnegative, every step has taken place in
 the plateau of the bump and therefore has its full translation size. -/
theorem iterate_nonneg_data (χ : E→ℝ) {η r₀ : ℝ} (hη : 0≤η)
    (hχ : ∀x,0≤χ x) (hplateau : ∀x,‖x‖≤r₀→χ x=1)
    {e : E} (he : ‖e‖=1) {x : E} (hx : ‖x‖≤r₀) (n : ℕ)
    (hn : 0≤ inner ℝ e ((step χ η e)^[n] x)) :
    ‖(step χ η e)^[n] x‖≤‖x‖ ∧
      inner ℝ e ((step χ η e)^[n] x)=inner ℝ e x-(n:ℝ)*η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn ⊢
    have hnprev : 0≤ inner ℝ e ((step χ η e)^[n] x) :=
      hn.trans (inner_step_le χ hη hχ he _)
    obtain ⟨hsmall,hcoord⟩ := ih hnprev
    refine ⟨(norm_step_le_of_nonneg χ hη hχ he hn).trans hsmall,?_⟩
    rw [inner_step χ η he,hplateau _ (hsmall.trans hx),hcoord]
    push_cast
    ring

theorem inner_iterate_le (χ : E→ℝ) {η : ℝ} (hη : 0≤η) (hχ : ∀x,0≤χ x)
    {e : E} (he : ‖e‖=1) (n : ℕ) (x : E) :
    inner ℝ e ((step χ η e)^[n] x)≤ inner ℝ e x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (inner_step_le χ hη hχ he _).trans ih

/-- The finite endpoint strictly separates all points whose nonnegative part
 lies in the plateau ball. This does not assume any separation conclusion. -/
theorem iterate_negative (χ : E→ℝ) {η r₀ : ℝ} (hη : 0≤η)
    (hχ : ∀x,0≤χ x) (hplateau : ∀x,‖x‖≤r₀→χ x=1)
    {e : E} (he : ‖e‖=1) (n : ℕ) (hn : r₀<(n:ℝ)*η)
    (x : E) (hx : 0≤ inner ℝ e x→‖x‖≤r₀) :
    inner ℝ e ((step χ η e)^[n] x)<0 := by
  by_contra h
  have hnonneg := le_of_not_gt h
  have hstart : 0≤ inner ℝ e x := hnonneg.trans (inner_iterate_le χ hη hχ he n x)
  have hsmall := hx hstart
  have hd := (iterate_nonneg_data χ hη hχ hplateau he hsmall n hnonneg).2
  have hc : inner ℝ e x≤r₀ :=
    (real_inner_le_norm e x).trans (by simpa [he] using hsmall)
  linarith

/-- Repeat the same actual time slice a finite number of times. -/
def repeatFamily (H : ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) :
    ℕ→ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞
  | 0,_ => Diffeomorph.refl 𝓘(ℝ,E) E ∞
  | n+1,u => (repeatFamily H n u).trans (H u)

@[simp] theorem repeatFamily_apply (H : ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    (n : ℕ) (u : ℝ) (x : E) : repeatFamily H n u x=(H u)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [repeatFamily,Function.iterate_succ_apply'] using congrArg (H u) ih

theorem contDiff_repeatFamily (H : ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    (hH : ContDiff ℝ ∞ (fun p:ℝ×E=>H p.1 p.2)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p:ℝ×E=>repeatFamily H n p.1 p.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih => exact hH.comp (contDiff_fst.prodMk ih)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A genuine compactly supported smooth diffeomorphism family with a strictly
 separated endpoint. The radii and unit direction are the only geometric input. -/
theorem exists_compression (e : E) (he : ‖e‖=1) {r₀ r₁ : ℝ}
    (hr₀ : 0<r₀) (hr : r₀<r₁) :
    ∃ H : ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞,
      ContDiff ℝ ∞ (fun p:ℝ×E=>H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p:ℝ×E=>(H p.1).symm p.2) ∧
      (∀x,H 0 x=x) ∧
      (∀u x,r₁≤‖x‖→H u x=x) ∧
      (∀x,(0≤ inner ℝ e x→‖x‖≤r₀)→inner ℝ e (H 1 x)<0) := by
  let χ : E→ℝ := cutoff r₀ r₁
  have hsmooth : ContDiff ℝ ∞ χ := contDiff_cutoff r₀ r₁
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (cutoff_hasCompactSupport (E:=E) hr₀ hr) hsmooth (by simp)
  let η : ℝ := 1/(2*((K:ℝ)+1))
  have hη : 0<η := by dsimp [η]; positivity
  let c : ℝ≥0 := ⟨η*(K:ℝ),mul_nonneg hη.le K.coe_nonneg⟩
  have hc : c<1 := by
    change η*(K:ℝ)<1
    dsimp [η]
    rw [one_div_mul_eq_div]
    apply (div_lt_iff₀ (by positivity : 0<2*((K:ℝ)+1))).mpr
    nlinarith [K.coe_nonneg]
  have hdev : LipschitzWith c (fun x=>step χ η e x-x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hbound := mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) hη.le
    have heq : ∀z,step χ η e z-z= -(η*χ z) • e := by
      intro z
      simp [step,sub_eq_add_neg,add_comm,add_left_comm]
    simp only [heq,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
    change |-(η*χ x)- -(η*χ y)| ≤ η*(K:ℝ)*‖x-y‖
    rw [show -(η*χ x)- -(η*χ y)= -(η*(χ x-χ y)) by ring,abs_neg,abs_mul,abs_of_pos hη]
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,mul_assoc,χ] using hbound
  have hg : ContDiff ℝ ∞ (step χ η e) :=
    contDiff_id.sub ((contDiff_const.mul hsmooth).smul contDiff_const)
  obtain ⟨H,hH,hHi,hH0,hH1,hfix⟩ :=
    SmoothNearIdentityIsotopy.exists_isotopy (step χ η e) hc hdev hg
  obtain ⟨n,hn⟩ := exists_nat_gt (r₀/η)
  have hn' : r₀<(n:ℝ)*η := (div_lt_iff₀ hη).mp hn
  refine ⟨repeatFamily H n,contDiff_repeatFamily H hH n,
    SmoothDiffeomorphFamilyInverse.contDiff_inverse_family _ (contDiff_repeatFamily H hH n),?_,?_,?_⟩
  · intro x
    rw [repeatFamily_apply]
    have hid : (H 0:E→E)=id := funext hH0
    simp [hid]
  · intro u x hx
    rw [repeatFamily_apply]
    have hfixed : H u x=x := hfix u x (by
      simp [step,χ,cutoff_outer hr₀ hr hx])
    exact Function.iterate_fixed hfixed n
  · intro x hx
    rw [repeatFamily_apply]
    have hone : (H 1:E→E)=step χ η e := funext hH1
    rw [hone]
    exact iterate_negative χ hη.le (cutoff_nonneg r₀ r₁)
      (fun x hx=>cutoff_inner hr₀ hr hx) he n hn' x hx

/-- The upward counterpart uses the same construction with the opposite unit
 direction. It fixes the same full outer annulus. -/
theorem exists_positive_compression (e : E) (he : ‖e‖=1) {r₀ r₁ : ℝ}
    (hr₀ : 0<r₀) (hr : r₀<r₁) :
    ∃ H : ℝ→Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞,
      ContDiff ℝ ∞ (fun p:ℝ×E=>H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p:ℝ×E=>(H p.1).symm p.2) ∧
      (∀x,H 0 x=x) ∧
      (∀u x,r₁≤‖x‖→H u x=x) ∧
      (∀x,(inner ℝ e x≤0→‖x‖≤r₀)→0< inner ℝ e (H 1 x)) := by
  obtain ⟨H,hH,hHi,hzero,hfix,hnegative⟩ :=
    exists_compression (-e) (by simpa using he) hr₀ hr
  refine ⟨H,hH,hHi,hzero,hfix,?_⟩
  intro x hx
  have h := hnegative x (by simpa only [inner_neg_left,neg_nonneg] using hx)
  simpa only [inner_neg_left,neg_lt_zero] using h

end ExtendibilityPaper.Geometry.DiskVerticalCompression

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.cutoff_inner,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.cutoff_outer,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.contDiff_cutoff,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.cutoff_hasCompactSupport,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.norm_step_le_of_nonneg,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.iterate_nonneg_data,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.iterate_negative,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.contDiff_repeatFamily,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.exists_compression,
      ``ExtendibilityPaper.Geometry.DiskVerticalCompression.exists_positive_compression] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
