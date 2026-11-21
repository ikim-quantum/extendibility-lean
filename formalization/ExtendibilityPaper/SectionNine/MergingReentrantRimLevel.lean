import ExtendibilityPaper.SectionNine.MergingSmoothMin
import ExtendibilityPaper.Geometry.SmoothDistanceTube

/-!
# Regular levels with a Lipschitz differential, and the sign-corrected smooth minimum

Two independent ingredients for rounding a reentrant corner.

The first part records what the smooth minimum does to the sign set
`{min p q ≤ 0}`: it only enlarges it, and a point of the enlarged set that
sees both branches has both arguments of the order of the transition width.
The differential of `smoothMin ε (-u) v` is the convex combination of `-du`
and `dv` with the weight of `smoothMax ε u (-v)`, and it is Lipschitz between
two points with the same constant as the smooth maximum.

The second part is independent of the smooth minimum. A function whose
differential varies by at most `K·|y-x|` along short segments issuing from a
zero `x` with gradient at least `m` has a quadratic chord estimate at `x`,
takes the sign of `t` at the normal offset `x + t·n(x)` for `|t| < m/K`, and
its normal offsets are injective below depth `m/(2K)`. Nothing is assumed
about the level being a manifold.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry

/-! ### The smooth minimum on a sign set -/

/-- The minimum of `-u` and `v` is the reflected maximum of `u` and `-v`. -/
theorem smoothMin_neg_left (ε u v : ℝ) : smoothMin ε (-u) v = -smoothMax ε u (-v) := by
  rw [smoothMin, neg_neg]

theorem smoothMin_le_min {ε : ℝ} (hε : 0 < ε) (p q : ℝ) : smoothMin ε p q ≤ min p q :=
  le_min (smoothMin_le_left hε p q) (smoothMin_le_right hε p q)

/-- In the transition strip the regularization is below the second branch by
at most the width. -/
theorem sub_le_smoothMin {ε p q : ℝ} (hε : 0 < ε) (h : q ≤ p + ε) : q - ε ≤ smoothMin ε p q := by
  have := smoothMax_le_add hε (show -p ≤ -q + ε by linarith)
  rw [smoothMin]
  linarith

/-- Rounding only enlarges the sign set of the minimum. -/
theorem smoothMin_nonpos_of_min_nonpos {ε p q : ℝ} (hε : 0 < ε) (h : min p q ≤ 0) :
    smoothMin ε p q ≤ 0 :=
  (smoothMin_le_min hε p q).trans h

/-- On the zero level both arguments are nonnegative. -/
theorem nonneg_of_smoothMin_eq_zero {ε p q : ℝ} (hε : 0 < ε) (h : smoothMin ε p q = 0) :
    0 ≤ p ∧ 0 ≤ q :=
  ⟨h ▸ smoothMin_le_left hε p q, h ▸ smoothMin_le_right hε p q⟩

/-- A point of the rounded sign set at which both arguments are positive lies
in the transition strip, and both arguments are of the order of the width. -/
theorem smoothMin_nonpos_of_pos_bounds {ε p q : ℝ} (hε : 0 < ε) (h : smoothMin ε p q ≤ 0)
    (hp : 0 < p) (hq : 0 < q) : p < q + ε ∧ q < p + ε ∧ p < 2*ε ∧ q ≤ ε := by
  have hpq : p < q + ε := by
    by_contra! far
    rw [smoothMin_of_ge hε far] at h
    linarith
  have hqp : q < p + ε := by
    by_contra! far
    rw [smoothMin_of_le hε far] at h
    linarith
  have hq' := sub_le_smoothMin hε hqp.le
  exact ⟨hpq, hqp, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of `smoothMin ε (-u) v` is the convex combination of
`-du` and `dv` with the weight of `smoothMax ε u (-v)`. -/
theorem hasFDerivAt_smoothMin_neg_comp {ε : ℝ} (hε : ε ≠ 0) {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ}
    {x : E} (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun z => smoothMin ε (-u z) (v z))
      (smoothMaxWeight ε (u x) (-v x) • -u' + (1 - smoothMaxWeight ε (u x) (-v x)) • v') x := by
  have hneg : HasFDerivAt (fun z => -u z) (-u') x := hu.neg
  have h := hasFDerivAt_smoothMin_comp hε hneg hv
  simpa only [neg_neg] using h

/-- The differential of a regularized minimum is Lipschitz between two points
with the same constant as that of the regularized maximum. -/
theorem norm_smoothMin_fderiv_sub_le {ε : ℝ} (hε : 0 < ε) {u v : E → ℝ} {x z : E}
    {ux uz vx vz : E →L[ℝ] ℝ} {Mu Mv L : ℝ}
    (hux : HasFDerivAt u ux x) (hvx : HasFDerivAt v vx x)
    (huz : HasFDerivAt u uz z) (hvz : HasFDerivAt v vz z)
    (hu : |u z - u x| ≤ Mu * ‖z - x‖) (hv : |v z - v x| ≤ Mv * ‖z - x‖)
    (hMu : ‖uz‖ ≤ Mu) (hMv : ‖vz‖ ≤ Mv)
    (hLu : ‖uz - ux‖ ≤ L * ‖z - x‖) (hLv : ‖vz - vx‖ ≤ L * ‖z - x‖) :
    ‖fderiv ℝ (fun y => smoothMin ε (u y) (v y)) z -
        fderiv ℝ (fun y => smoothMin ε (u y) (v y)) x‖ ≤
      (4 / ε * (Mu + Mv) ^ 2 + L) * ‖z - x‖ := by
  have nux : HasFDerivAt (fun y => -u y) (-ux) x := hux.neg
  have nvx : HasFDerivAt (fun y => -v y) (-vx) x := hvx.neg
  have nuz : HasFDerivAt (fun y => -u y) (-uz) z := huz.neg
  have nvz : HasFDerivAt (fun y => -v y) (-vz) z := hvz.neg
  have key := norm_smoothMax_fderiv_sub_le hε nux nvx nuz nvz
    (Mu := Mu) (Mv := Mv) (L := L)
    (by rw [neg_sub_neg, abs_sub_comm]; exact hu) (by rw [neg_sub_neg, abs_sub_comm]; exact hv)
    (by rw [norm_neg]; exact hMu) (by rw [norm_neg]; exact hMv)
    (by rw [neg_sub_neg, norm_sub_rev]; exact hLu) (by rw [neg_sub_neg, norm_sub_rev]; exact hLv)
  have dz := (hasFDerivAt_smoothMax_comp hε.ne' nuz nvz).differentiableAt
  have dx := (hasFDerivAt_smoothMax_comp hε.ne' nux nvx).differentiableAt
  have ez : fderiv ℝ (fun y => smoothMin ε (u y) (v y)) z =
      -fderiv ℝ (fun y => smoothMax ε (-u y) (-v y)) z := dz.hasFDerivAt.neg.fderiv
  have ex : fderiv ℝ (fun y => smoothMin ε (u y) (v y)) x =
      -fderiv ℝ (fun y => smoothMax ε (-u y) (-v y)) x := dx.hasFDerivAt.neg.fderiv
  rw [ez, ex, neg_sub_neg, norm_sub_rev]
  exact key

/-! ### Levels with a Lipschitz differential -/

/-- The first-order remainder between the ends of a segment along which the
differential stays within `K·|y-x|` of its value at the base point. -/
theorem abs_sub_fderiv_apply_le_of_segment {f : E → ℝ} {x y : E} {K : ℝ}
    (ctrl : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖y - x‖) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ K * ‖y - x‖ * ‖y - x‖ := by
  let D := fderiv ℝ f
  have deriv (z) (hz : z ∈ segment ℝ x y) : HasFDerivWithinAt (fun u => f u - D x u)
      (D z - D x) (segment ℝ x y) z :=
    ((ctrl z hz).1.hasFDerivAt.sub (D x).hasFDerivAt).hasFDerivWithinAt
  have taylor := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le deriv
    (fun z hz => (ctrl z hz).2) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have algebra : f y - D x y - (f x - D x x) = f y - f x - D x (y - x) := by rw [map_sub]; ring
  change ‖f y - D x y - (f x - D x x)‖ ≤ _ at taylor
  rwa [algebra, Real.norm_eq_abs] at taylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A chord between two points of the same level is quadratically orthogonal
to the normal at its base point. -/
theorem abs_inner_normal_chord_le {f : H → ℝ} {x y : H} {m K : ℝ} (hm : 0 < m)
    (grad : m ≤ ‖fderiv ℝ f x‖) (level : f y = f x)
    (ctrl : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖y - x‖) :
    |⟪SmoothLevel.normal f x, y - x⟫_ℝ| ≤ K / m * ‖y - x‖ ^ 2 := by
  have taylor := abs_sub_fderiv_apply_le_of_segment ctrl
  rw [level, sub_self, zero_sub, abs_neg] at taylor
  rw [SmoothLevel.normal, real_inner_smul_left, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), SmoothLevel.norm_scalarGradient,
    SmoothLevel.inner_scalarGradient]
  have inv := inv_anti₀ hm grad
  calc
    _ ≤ m⁻¹ * (K * ‖y - x‖ * ‖y - x‖) :=
      mul_le_mul inv taylor (abs_nonneg _) (inv_nonneg.mpr hm.le)
    _ = _ := by ring

/-- The differential at a regular point evaluates on the normal to its norm. -/
theorem fderiv_apply_normal {f : H → ℝ} {x : H} (hx : 0 < ‖fderiv ℝ f x‖) :
    fderiv ℝ f x (SmoothLevel.normal f x) = ‖fderiv ℝ f x‖ := by
  rw [← SmoothLevel.inner_scalarGradient, SmoothLevel.normal, real_inner_smul_right,
    real_inner_self_eq_norm_sq, SmoothLevel.norm_scalarGradient]
  field_simp

/-- Along the normal line through a regular zero the function has the sign of
the offset, for every offset of magnitude less than `m/K`. -/
theorem normalOffset_sign {f : H → ℝ} {x : H} {m K t : ℝ} (hm : 0 < m)
    (grad : m ≤ ‖fderiv ℝ f x‖) (zero : f x = 0) (ht0 : t ≠ 0) (ht : |t| * K < m)
    (ctrl : ∀ z ∈ segment ℝ x (x + t • SmoothLevel.normal f x), DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * |t|) :
    0 < t * f (x + t • SmoothLevel.normal f x) := by
  have pos : 0 < ‖fderiv ℝ f x‖ := hm.trans_le grad
  have unit := SmoothLevel.norm_normal f pos
  set n := SmoothLevel.normal f x
  have len : ‖x + t • n - x‖ = |t| := by
    rw [add_sub_cancel_left, norm_smul, unit, mul_one, Real.norm_eq_abs]
  have taylor := abs_sub_fderiv_apply_le_of_segment (f := f) (x := x) (y := x + t • n) (K := K)
    (by rw [len]; exact ctrl)
  rw [len, zero, sub_zero, add_sub_cancel_left, map_smul, smul_eq_mul,
    fderiv_apply_normal pos] at taylor
  obtain ⟨low, high⟩ := abs_le.mp taylor
  have tpos : 0 < |t| := abs_pos.mpr ht0
  have gap : 0 < |t| * (‖fderiv ℝ f x‖ - |t| * K) := mul_pos tpos (by linarith)
  rcases lt_or_gt_of_ne ht0 with neg | positive
  · rw [abs_of_neg neg] at low high gap
    nlinarith
  · rw [abs_of_pos positive] at low high gap
    nlinarith

/-- Normal offsets from a set of regular zeros are injective below depth
`m/(2K)`, where `m` bounds the gradient from below and `K` is the Lipschitz
constant of the differential along short chords of the set. -/
theorem normalOffset_injOn_of_fderiv_segment_bound {f : H → ℝ} {P : Set H} {m K r : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hr : 2 * r * (K / m) < 1)
    (zero : ∀ x ∈ P, f x = 0) (grad : ∀ x ∈ P, m ≤ ‖fderiv ℝ f x‖)
    (ctrl : ∀ x ∈ P, ∀ y ∈ P, dist x y < 2 * r → ∀ z ∈ segment ℝ x y,
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖y - x‖) :
    InjOn (fun v : H × ℝ => v.1 + v.2 • SmoothLevel.normal f v.1) (P ×ˢ Ioo (-r) r) := by
  apply normalOffset_injOn_of_short_chord_bound (C := K / m) _ (div_nonneg hK hm.le) hr
  · intro x hx
    exact SmoothLevel.norm_normal f (hm.trans_le (grad x hx))
  · intro x hx y hy short
    exact abs_inner_normal_chord_le hm (grad x hx) ((zero y hy).trans (zero x hx).symm)
      (ctrl x hx y hy short)

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.smoothMin_nonpos_of_pos_bounds,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hasFDerivAt_smoothMin_neg_comp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.norm_smoothMin_fderiv_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.abs_inner_normal_chord_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.normalOffset_sign,
      ``ExtendibilityPaper.SectionNine.StandardMerging.normalOffset_injOn_of_fderiv_segment_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
