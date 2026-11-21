import ExtendibilityPaper.SectionNine.BridgeSlitRim
import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferenceFold

/-! On the reference cut ball, the square-root chart at an attaching rim is
an ordinary smooth coordinate on the uncut ball. In a meridian its value is
the Cayley coordinate, including at the branch point of the fold. -/
noncomputable section
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim
open BridgeSpine.ThreeDiskReference

def cayley (q : ℂ) : ℂ := (q-Complex.I)/(q+Complex.I)
def cayleyInv (z : ℂ) : ℂ := Complex.I*(1+z)/(1-z)

theorem cayleyInv_cayley {q : ℂ} (h : q+Complex.I ≠ 0) :
    cayleyInv (cayley q) = q := by
  have d : 1 - cayley q ≠ 0 := by
    intro e
    have hh := (div_eq_iff h).mp (show (q-Complex.I)/(q+Complex.I)=1 by
      change cayley q = 1; linear_combination -e)
    have : Complex.I=0 := by linear_combination -(1/2:ℂ)*hh
    exact Complex.I_ne_zero this
  apply (div_eq_iff d).2
  unfold cayley
  field_simp
  ring

theorem cayley_cayleyInv {z : ℂ} (h : 1-z ≠ 0) : cayley (cayleyInv z) = z := by
  have d : cayleyInv z + Complex.I ≠ 0 := by
    intro e
    have hh := (div_eq_iff h).mp (show Complex.I*(1+z)/(1-z) = -Complex.I by
      change cayleyInv z = -Complex.I; linear_combination e)
    exact Complex.I_ne_zero (by linear_combination (1/2:ℂ)*hh)
  apply (div_eq_iff d).2
  unfold cayleyInv
  field_simp
  ring

theorem smooth_cayley {q : ℂ} (h : q+Complex.I ≠ 0) : ContDiffAt ℝ ∞ cayley q := by
  have hol : ContDiffAt ℂ ∞ cayley q := (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const) h
  exact hol.restrict_scalars ℝ

theorem smooth_cayleyInv {z : ℂ} (h : 1-z ≠ 0) : ContDiffAt ℝ ∞ cayleyInv z := by
  have hol : ContDiffAt ℂ ∞ cayleyInv z := (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
    (contDiffAt_const.sub contDiffAt_id) h
  exact hol.restrict_scalars ℝ

private theorem shifted_ne {q : ℂ} (hi : 0 ≤ q.im) : q+Complex.I ≠ 0 := by
  intro h
  have h₁ := congrArg Complex.im h
  simp at h₁
  linarith

theorem cayley_re (q : ℂ) : (cayley q).re = (q.re^2+q.im^2-1)/Complex.normSq (q+Complex.I) := by
  simp only [cayley, Complex.div_re, Complex.sub_re, Complex.add_re, Complex.I_re, sub_zero,
    add_zero,Complex.sub_im,Complex.add_im,Complex.I_im]
  ring

theorem cayley_im (q : ℂ) : (cayley q).im = (-2*q.re)/Complex.normSq (q+Complex.I) := by
  simp only [cayley,Complex.div_im,Complex.sub_re,Complex.add_re,Complex.I_re,sub_zero,
    add_zero,Complex.sub_im,Complex.add_im,Complex.I_im]
  ring

theorem cayley_of_fold {q w : ℂ} (hq : 0 ≤ q.im) (hw : 0 ≤ w.im)
    (eq : w*profDen q = profNum q) : cayley w = Complex.I*(cayley q)^2 := by
  have hD : profDen q ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    have sum := profNum_add_profDen q
    rw [←eq,h] at sum
    have z : q = 0 := by linear_combination -(1/4:ℂ)*sum
    simp [z,profDen] at h
  have e := (cayley_square eq).resolve_right hD
  unfold cayley
  field_simp [shifted_ne hq,shifted_ne hw]
  linear_combination e

/-- The signed horizontal coordinate of an unfolded meridian and its inward
coordinate are ordinary smooth real coordinates of the original meridian. -/
def meridian (q : ℂ) : ℝ × ℝ := (-(cayley q).im, -(cayley q).re)

def meridianInv (p : ℝ × ℝ) : ℂ := cayleyInv ⟨-p.2,-p.1⟩

theorem smooth_meridian {q : ℂ} (hq : q+Complex.I ≠ 0) : ContDiffAt ℝ ∞ meridian q :=
  ((Complex.imCLM.contDiff.contDiffAt.comp q (smooth_cayley hq)).neg).prodMk
    ((Complex.reCLM.contDiff.contDiffAt.comp q (smooth_cayley hq)).neg)

theorem smooth_meridianInv {p : ℝ × ℝ} (h : 1-(⟨-p.2,-p.1⟩:ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ meridianInv p := by
  apply (smooth_cayleyInv h).comp p
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    (contDiffAt_snd.neg.prodMk contDiffAt_fst.neg)

theorem meridianInv_meridian {q : ℂ} (h : q+Complex.I ≠ 0) : meridianInv (meridian q) = q := by
  simpa [meridianInv,meridian] using cayleyInv_cayley h

theorem meridian_meridianInv {p : ℝ × ℝ} (h : 1-(⟨-p.2,-p.1⟩:ℂ) ≠ 0) :
    meridian (meridianInv p) = p := by
  simp [meridian,meridianInv,cayley_cayleyInv h]

private theorem unfold_square (p : Half) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : p.1 = x^2-y^2) (ht : p.2.val = 2*x*y) :
    chart (Quot.mk Glue (.inl p)) = (x,⟨y,hy⟩) ∧
    chart (Quot.mk Glue (.inr p)) = (-x,⟨y,hy⟩) := by
  have eq : foldPoint (x,⟨y,hy⟩) = p := Prod.ext hs.symm (Subtype.ext (by
    change 2*|x| * y = _; rw [abs_of_nonneg hx,ht]))
  have read := unfold_foldSlit (x,⟨y,hy⟩)
  rw [foldSlit,ite_eq_left hx,eq] at read
  constructor
  · exact read
  · change (-(plus p).1,(plus p).2) = (-x,⟨y,hy⟩)
    change plus p = (x,⟨y,hy⟩) at read
    rw [read]

/-- On both sheets the actual rational fold followed by slit unfolding has
the smooth meridian coordinate of the original half-ball, with the sign of
the axial coordinate reversed on the second sheet. This includes the rim. -/
theorem chart_of_folded_meridian {q w : ℂ} (hq : 0 ≤ q.im) (hw : 0 ≤ w.im)
    (axial : 0 ≤ q.re) (inside : q.re^2+q.im^2 ≤ 1) (eq : w*profDen q = profNum q) :
    ∃ (p : Half), p.1 = -(cayley w).im ∧ p.2.val = -(cayley w).re ∧
      ((chart (Quot.mk Glue (.inl p))).1,(chart (Quot.mk Glue (.inl p))).2.val) = meridian q ∧
      ((chart (Quot.mk Glue (.inr p))).1,(chart (Quot.mk Glue (.inr p))).2.val) =
        (-(meridian q).1,(meridian q).2) := by
  have e := cayley_of_fold hq hw eq
  have x : 0 ≤ -(cayley q).im := by
    rw [cayley_im]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _))
  have y : 0 ≤ -(cayley q).re := by
    rw [cayley_re]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _))
  have s : -(cayley w).im = (-(cayley q).im)^2-(-(cayley q).re)^2 := by
    rw [e]
    simp [pow_two,Complex.mul_re,Complex.mul_im]
  have t : -(cayley w).re = 2*(-(cayley q).im)*(-(cayley q).re) := by
    rw [e]; simp [pow_two,Complex.mul_re,Complex.mul_im]; ring
  let p : Half := (-(cayley w).im,⟨-(cayley w).re,by change 0 ≤ -(cayley w).re; rw [t]; positivity⟩)
  obtain ⟨left,right⟩ := unfold_square p _ _ x y s t
  exact ⟨p,rfl,rfl,by rw [left]; rfl,by rw [right]; rfl⟩

/-- For every point of the physical reference half-ball the normal-plane
chart agrees with the smooth meridian coordinate of that point. -/
theorem reference_halfBall_chart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {axis v : V} (hp : ‖axis‖ = 1) (hv : v ∈ halfBall axis) :
    let q := profile axis v
    let w := profile axis (fold axis v)
    ∃ p : Half, p.1 = -(cayley w).im ∧ p.2.val = -(cayley w).re ∧
      ((chart (Quot.mk Glue (.inl p))).1,(chart (Quot.mk Glue (.inl p))).2.val) = meridian q ∧
      ((chart (Quot.mk Glue (.inr p))).1,(chart (Quot.mk Glue (.inr p))).2.val) =
        (-(meridian q).1,(meridian q).2) := by
  have small : ‖v‖^2 ≤ 1 := by nlinarith [hv.1,norm_nonneg v]
  have d : foldDen axis v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_den hv.2 (inner_sq_le hp v) small))
  apply chart_of_folded_meridian (norm_nonneg _) (norm_nonneg _) hv.2
  · exact (profile_sq hp v).le.trans small
  · exact profile_fold_mul hp d

end ExtendibilityPaper.SectionNine.BridgeSlitRim
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSlitRim.chart_of_folded_meridian,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.reference_halfBall_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.meridianInv_meridian,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.meridian_meridianInv,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_meridian,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_meridianInv] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
