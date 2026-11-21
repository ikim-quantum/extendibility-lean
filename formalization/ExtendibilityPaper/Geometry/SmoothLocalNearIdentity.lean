import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth globalization of an actual local map tangent to the identity

A cutoff of the local deviation yields a globally smooth perturbation of
the identity with Lipschitz constant at most one half. Smoothness is assumed
on an actual neighborhood: `ContDiffAt` at infinite order alone does not
provide one common smooth neighborhood in mathlib.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothLocalNearIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem cutoff_lipschitz
    {r κ K : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    {u : E → E} {χ : E → ℝ}
    (hχ : ∀ x, ‖χ x‖ ≤ 1)
    (hχlip : ∀ x y, dist (χ x) (χ y) ≤ K / r * dist x y)
    (hu : ∀ x y, χ x ≠ 0 → χ y ≠ 0 → dist (u x) (u y) ≤ κ * dist x y)
    (hunorm : ∀ x, χ x ≠ 0 → ‖u x‖ ≤ κ * (2*r)) :
    ∀ x y, dist (χ x • u x) (χ y • u y) ≤ (1+2*K)*κ*dist x y := by
  intro x y
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · simp only [hx, hy, zero_smul, dist_self]
      positivity
    · calc
        dist (χ x • u x) (χ y • u y) = dist (χ x) (χ y) * ‖u y‖ := by
          simp [hx, norm_smul, dist_eq_norm]
        _ ≤ (K/r*dist x y) * (κ*(2*r)) :=
          mul_le_mul (hχlip x y) (hunorm y hy) (norm_nonneg _) (by positivity)
        _ = 2*K*κ*dist x y := by field_simp
        _ ≤ (1+2*K)*κ*dist x y := by nlinarith [mul_nonneg hκ (dist_nonneg (x := x) (y := y))]
  · by_cases hy : χ y = 0
    · calc
        dist (χ x • u x) (χ y • u y) = dist (χ x) (χ y) * ‖u x‖ := by
          simp [hy, norm_smul, dist_eq_norm]
        _ ≤ (K/r*dist x y) * (κ*(2*r)) :=
          mul_le_mul (hχlip x y) (hunorm x hx) (norm_nonneg _) (by positivity)
        _ = 2*K*κ*dist x y := by field_simp
        _ ≤ (1+2*K)*κ*dist x y := by nlinarith [mul_nonneg hκ (dist_nonneg (x := x) (y := y))]
    · calc
        dist (χ x • u x) (χ y • u y) ≤
            dist (χ x • u x) (χ x • u y) + dist (χ x • u y) (χ y • u y) :=
          dist_triangle _ _ _
        _ = ‖χ x‖ * dist (u x) (u y) + dist (χ x) (χ y) * ‖u y‖ := by
          rw [dist_smul₀]
          congr 1
          simp only [dist_eq_norm, ← sub_smul, norm_smul]
        _ ≤ 1 * (κ*dist x y) + (K/r*dist x y)*(κ*(2*r)) :=
          add_le_add (mul_le_mul (hχ x) (hu x y hx hy) dist_nonneg zero_le_one)
            (mul_le_mul (hχlip x y) (hunorm y hy) (norm_nonneg _) (by positivity))
        _ = (1+2*K)*κ*dist x y := by field_simp

/-- A local smooth map fixing zero with identity derivative has a globally
smooth extension equal to the identity outside a ball of twice the radius
of agreement. The global deviation is one-half Lipschitz. -/
theorem exists_globalization_within {g : E → E} {U : Set E}
    (hU : IsOpen U) (h0U : (0 : E) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hg0 : g 0 = 0) (hD : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : E) (2*r) ⊆ U ∧
      ∃ G : E → E, ContDiff ℝ ∞ G ∧
      EqOn G g (ball 0 r) ∧
      (∀ x, x ∉ ball 0 (2*r) → G x = x) ∧
      LipschitzWith (1/2) (fun x => G x - x) := by
  let ρ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    ρ.hasCompactSupport (ρ.contDiff : ContDiff ℝ ∞ ρ) (by simp)
  let κ : ℝ := 1 / (2 * (1+2*(K : ℝ)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκeq : (1+2*(K : ℝ))*κ = 1/2 := by
    dsimp [κ]
    field_simp
  let u : E → E := fun x => g x - x
  have hu0 : u 0 = 0 := by simp [u, hg0]
  have huc : ContDiffAt ℝ 1 u 0 :=
    ((hg.contDiffAt (hU.mem_nhds h0U)).sub contDiffAt_id).of_le (by simp)
  have hDu : fderiv ℝ u 0 = 0 := by
    change fderiv ℝ (g - id) 0 = 0
    rw [fderiv_sub ((hg.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp))
      differentiableAt_id, hD, fderiv_id, sub_self]
  obtain ⟨V, hV, huLip⟩ := huc.exists_lipschitzOnWith_of_nnnorm_lt
    ⟨κ, hκ.le⟩ (by rw [hDu, nnnorm_zero]; exact hκ)
  obtain ⟨t, ht, htUV⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) hV)
  let r := t/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hball : closedBall (0 : E) (2*r) ⊆ U ∩ V := by
    intro x hx
    apply htUV
    rw [mem_ball, dist_zero_right]
    have hx' : ‖x‖ ≤ 2*r := by simpa only [mem_closedBall, dist_zero_right] using hx
    dsimp [r] at hx'
    linarith
  let χ : E → ℝ := fun x => ρ (r⁻¹ • x)
  have hχc : ContDiff ℝ ∞ χ := ρ.contDiff.comp (contDiff_const.smul contDiff_id)
  have hχnorm : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    simpa only [χ, Real.norm_eq_abs, abs_of_nonneg ρ.nonneg] using
      (ρ.le_one : ρ (r⁻¹ • x) ≤ 1)
  have hχzero : ∀ x, 2*r ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    apply ρ.zero_of_le_dist
    change 2 ≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (le_inv_mul_iff₀ hr).mpr (by simpa only [mul_comm r] using hx)
  have hχsupport : ∀ x, χ x ≠ 0 → x ∈ closedBall (0 : E) (2*r) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact (lt_of_not_ge (fun h => hx (hχzero x h))).le
  have hχtsupport : tsupport χ ⊆ closedBall (0 : E) (2*r) :=
    closure_minimal (fun x hx => hχsupport x hx) isClosed_closedBall
  let v : E → E := fun x => χ x • u x
  have hvc : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχc.contDiffAt.smul
        ((hg.contDiffAt (hU.mem_nhds (hball (hχtsupport hx)).1)).sub contDiffAt_id)
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp only [v, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hχlip : ∀ x y, dist (χ x) (χ y) ≤ (K : ℝ)/r * dist x y := by
    intro x y
    have hh := hK.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
    simpa only [χ, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      div_eq_mul_inv, mul_assoc] using hh
  have hunorm : ∀ x, χ x ≠ 0 → ‖u x‖ ≤ κ*(2*r) := by
    intro x hx
    have hvx := (hball (hχsupport x hx)).2
    have hv0 : (0 : E) ∈ V := mem_of_mem_nhds hV
    have hh := huLip.dist_le_mul x hvx 0 hv0
    simp only [hu0, dist_zero_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_zero_right] using hχsupport x hx) hκ.le)
  have hvLip : LipschitzWith (1/2) v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hh := cutoff_lipschitz hr hκ.le K.coe_nonneg hχnorm hχlip
      (fun x y hx hy => huLip.dist_le_mul x
        (hball (hχsupport x hx)).2 y (hball (hχsupport y hy)).2) hunorm x y
    simpa only [hκeq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hh
  refine ⟨r, hr, fun _ hx => (hball hx).1, fun x => x + v x,
    contDiff_id.add hvc, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : ‖x‖ ≤ r := (by simpa only [mem_ball, dist_zero_right] using hx : ‖x‖ < r).le
    have hχone : χ x = 1 := by
      apply ρ.one_of_mem_closedBall
      change dist (r⁻¹ • x) 0 ≤ 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx')
    simp [v, hχone, u]
  · intro x hx
    have hχx := hχzero x (by simpa only [mem_ball, dist_zero_right, not_lt] using hx)
    simp [v, hχx]
  · simpa only [add_sub_cancel_left] using hvLip

/-- The convenient form retaining the global map and its exact local and
exterior formulas. -/
theorem exists_globalization {g : E → E} {U : Set E}
    (hU : IsOpen U) (h0U : (0 : E) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hg0 : g 0 = 0) (hD : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : E → E, ContDiff ℝ ∞ G ∧
      EqOn G g (ball 0 r) ∧
      (∀ x, x ∉ ball 0 (2*r) → G x = x) ∧
      LipschitzWith (1/2) (fun x => G x - x) := by
  obtain ⟨r, hr, _, hG⟩ := exists_globalization_within hU h0U hg hg0 hD
  exact ⟨r, hr, hG⟩

/-- Smoothness on any genuine neighborhood suffices; openness of the
supplied set is unnecessary. -/
theorem exists_globalization_of_nhds {g : E → E} {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) (hg : ContDiffOn ℝ ∞ g U)
    (hg0 : g 0 = 0) (hD : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : E) (2*r) ⊆ U ∧
      ∃ G : E → E, ContDiff ℝ ∞ G ∧
        EqOn G g (ball 0 r) ∧
        (∀ x, x ∉ ball 0 (2*r) → G x = x) ∧
        LipschitzWith (1/2) (fun x => G x - x) := by
  obtain ⟨V, hVU, hV, h0V⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨r, hr, hrV, hG⟩ := exists_globalization_within hV h0V (hg.mono hVU) hg0 hD
  exact ⟨r, hr, hrV.trans hVU, hG⟩

end ExtendibilityPaper.Geometry.SmoothLocalNearIdentity

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLocalNearIdentity.exists_globalization_within,
      ``ExtendibilityPaper.Geometry.SmoothLocalNearIdentity.exists_globalization,
      ``ExtendibilityPaper.Geometry.SmoothLocalNearIdentity.exists_globalization_of_nhds] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
