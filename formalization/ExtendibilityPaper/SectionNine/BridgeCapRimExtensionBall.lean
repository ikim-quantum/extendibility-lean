import ExtendibilityPaper.SectionNine.BridgeCapRimExtensionHalfspace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth extension across the unit sphere near one of its points. An
explicit flattening sends the unit ball to a half-space, where the
one-sided extension applies to the localized map. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension

universe u
variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The flattening keeps the component tangent to the sphere at `x0` and
replaces the height by `(‖x‖^2 - 1) / 2`. -/
private def flat (x0 x : V) : V := x + ((‖x‖^2 - 1)/2 - ⟪x0, x⟫) • x0

/-- The inverse of the flattening on the side of the sphere facing `x0`. -/
private def unflat (x0 y : V) : V :=
  (y - ⟪x0, y⟫ • x0) + Real.sqrt (1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2) • x0

private theorem contDiff_flat (x0 : V) : ContDiff ℝ ∞ (flat x0) :=
  contDiff_id.add (((((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2).sub
    (contDiff_const.inner ℝ contDiff_id)).smul contDiff_const)

private theorem contDiffOn_unflat (x0 : V) : ContDiffOn ℝ ∞ (unflat x0)
    {y | 0 < 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2} := by
  have tan : ContDiff ℝ ∞ fun y : V => y - ⟪x0, y⟫ • x0 :=
    contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)
  have arg : ContDiff ℝ ∞ fun y : V => 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).sub
      (tan.norm_sq ℝ)
  exact tan.contDiffOn.add ((arg.contDiffOn.sqrt
    (fun y (hy : 0 < 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2) => hy.ne')).smul contDiffOn_const)

variable {x0 : V} (h0 : ‖x0‖ = 1)
include h0

private theorem inner_self_one : ⟪x0, x0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h0]
  norm_num

private theorem norm_sq_tangent (y : V) : ‖y - ⟪x0, y⟫ • x0‖^2 = ‖y‖^2 - ⟪x0, y⟫^2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x0 y, norm_smul, mul_pow, h0,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem inner_flat (x : V) : ⟪x0, flat x0 x⟫ = (‖x‖^2 - 1)/2 := by
  rw [flat, inner_add_right, inner_smul_right, inner_self_one h0]
  ring

private theorem flat_tangent (x : V) :
    flat x0 x - ⟪x0, flat x0 x⟫ • x0 = x - ⟪x0, x⟫ • x0 := by
  rw [inner_flat h0, flat]
  module

private theorem unflat_flat {x : V} (hx : 0 < ⟪x0, x⟫) : unflat x0 (flat x0 x) = x := by
  rw [unflat, flat_tangent h0, inner_flat h0, norm_sq_tangent h0]
  have e : 1 + 2 * ((‖x‖^2 - 1)/2) - (‖x‖^2 - ⟪x0, x⟫^2) = ⟪x0, x⟫^2 := by ring
  rw [e, Real.sqrt_sq hx.le, sub_add_cancel]

private theorem norm_sq_unflat {y : V} (hy : 0 ≤ 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2) :
    ‖unflat x0 y‖^2 = 1 + 2 * ⟪x0, y⟫ := by
  have orth : ⟪y - ⟪x0, y⟫ • x0, x0⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, inner_self_one h0, real_inner_comm x0 y]
    ring
  rw [unflat, norm_add_sq_real, inner_smul_right, orth, norm_smul, mul_pow, h0, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hy]
  ring

/-- A map which is smooth on the closed unit ball has, near every point of the
unit sphere, an ordinary smooth extension to an open neighborhood. -/
theorem exists_local_extension_at_sphere [FiniteDimensional ℝ V] [CompleteSpace W] {f : V → W}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ U : Set V, IsOpen U ∧ x0 ∈ U ∧
      ∃ g : V → W, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ closedBall 0 1) := by
  let ℓ : V →L[ℝ] ℝ := innerSL ℝ x0
  let dom : Set V := {y | 0 < 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2}
  have openDom : IsOpen dom := isOpen_lt continuous_const (by fun_prop)
  have ballDom (y : V) (hy : ‖y‖ ≤ 1/4) : y ∈ dom := by
    change 0 < 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2
    rw [norm_sq_tangent h0]
    have h1 : |⟪x0, y⟫| ≤ ‖y‖ := by
      have := abs_real_inner_le_norm x0 y
      rwa [h0, one_mul] at this
    have h2 := (abs_le.mp h1).1
    have h3 : ‖y‖^2 ≤ (1/4)^2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    nlinarith [sq_nonneg ⟪x0, y⟫]
  let χ : ContDiffBump (0 : V) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let fh (y : V) : W := χ y • f (unflat x0 y)
  have suppf (y : V) (hy : 1/4 < ‖y‖) : fh y = 0 := by
    have z : χ y = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
    change χ y • f (unflat x0 y) = 0
    rw [z, zero_smul]
  have maps : MapsTo (unflat x0) ({y | ℓ y ≤ 0} ∩ dom) (closedBall 0 1) := by
    rintro y ⟨hy, hd⟩
    have hy' : ⟪x0, y⟫ ≤ 0 := hy
    have hd' : 0 < 1 + 2 * ⟪x0, y⟫ - ‖y - ⟪x0, y⟫ • x0‖^2 := hd
    have e := norm_sq_unflat h0 hd'.le
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by rw [e]; linarith)
  have smoothf : ContDiffOn ℝ ∞ fh {y | ℓ y ≤ 0} := by
    intro y hy
    by_cases hd : y ∈ dom
    · have c1 : ContDiffWithinAt ℝ ∞ (f ∘ unflat x0) ({y | ℓ y ≤ 0} ∩ dom) y :=
        (hf.comp ((contDiffOn_unflat x0).mono inter_subset_right) maps) y ⟨hy, hd⟩
      have c2 : ContDiffWithinAt ℝ ∞ (f ∘ unflat x0) {y | ℓ y ≤ 0} y :=
        c1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (openDom.mem_nhds hd))
      exact χ.contDiff.contDiffWithinAt.smul c2
    · have far : 1/4 < ‖y‖ := by
        by_contra h
        exact hd (ballDom y (not_lt.mp h))
      refine (contDiffWithinAt_const (c := (0:W))).congr_of_eventuallyEq ?_ (suppf y far)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds far)] with w hw using suppf w hw
  obtain ⟨gh, sg, agree⟩ := exists_contDiff_extension_halfspace_of_support ℓ x0
    (inner_self_one h0) smoothf (r := 1/4) suppf
  have flat0 : flat x0 x0 = 0 := by
    rw [flat, h0, inner_self_one h0]
    norm_num
  refine ⟨{x | 0 < ⟪x0, x⟫} ∩ flat x0 ⁻¹' ball 0 (1/8),
    (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_ball.preimage (contDiff_flat x0).continuous), ⟨?_, ?_⟩, gh ∘ flat x0,
    (sg.comp (contDiff_flat x0)).contDiffOn, ?_⟩
  · change 0 < ⟪x0, x0⟫
    rw [inner_self_one h0]
    norm_num
  · change flat x0 x0 ∈ ball 0 (1/8)
    rw [flat0]
    exact mem_ball_self (by norm_num)
  · rintro x ⟨⟨hx, hb⟩, hB⟩
    have low : ℓ (flat x0 x) ≤ 0 := by
      change ⟪x0, flat x0 x⟫ ≤ 0
      rw [inner_flat h0]
      have : ‖x‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr (mem_closedBall_zero_iff.mp hB)
      linarith
    change gh (flat x0 x) = f x
    rw [agree _ low]
    change χ (flat x0 x) • f (unflat x0 (flat x0 x)) = f x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hb), one_smul, unflat_flat h0 hx]

end ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension
