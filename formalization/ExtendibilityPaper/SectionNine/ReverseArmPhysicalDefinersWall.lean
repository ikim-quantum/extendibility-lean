import ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefinersProfile

/-! # The height wall definer of the replacement lens

An alternative wall for the completed arm holes is a level of the height
above the graph of the equator of the replacement lens. In the coordinates
of the lens this height is the vertical coordinate minus the mean of the two
smoothed sheet heights. It is defined on the whole space, it is
`10/7`-Lipschitz, and its derivative is Lipschitz with the constant of the
derivatives of the smoothed sheets, the mollifier constant divided by the
smoothing scale. Neither bound refers to the nearest-point projection onto
the boundary sphere or onto the equator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseUniformCompletedArm

variable {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "wl" => wall ρ f g hf hg

/-- The two coordinate projections of the Euclidean product. -/
def fstL (d : ℕ) : WithLp 2 (Ambient d × ℝ) →L[ℝ] Ambient d :=
  (ContinuousLinearMap.fst ℝ (Ambient d) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).toContinuousLinearMap

def sndL (d : ℕ) : WithLp 2 (Ambient d × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Ambient d) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).toContinuousLinearMap

theorem norm_fst_le (P : W) : ‖P.fst‖ ≤ ‖P‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 P
  have h2 : ‖P.fst‖^2 ≤ ‖P‖^2 := by nlinarith [sq_nonneg ‖P.snd‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

theorem norm_fstL_le : ‖fstL d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun P => by
    rw [one_mul]
    change ‖P.fst‖ ≤ ‖P‖
    exact norm_fst_le P)

include hρ in
/-- The derivative of the height above the equator graph. -/
theorem wall_hasFDerivAt (P : W) :
    HasFDerivAt (wl) (sndL d - ((1/2:ℝ) • (fderiv ℝ (lo) P.fst + fderiv ℝ (up) P.fst)).comp
      (fstL d)) P := by
  have hl := ((smoothedSheetHeight_spec d hρ f hf).1.differentiable (by simp) P.fst).hasFDerivAt
  have hu := ((smoothedSheetHeight_spec d hρ g hg).1.differentiable (by simp) P.fst).hasFDerivAt
  have hfst : HasFDerivAt (fun Q : W => Q.fst) (fstL d) P := (fstL d).hasFDerivAt
  have hsnd : HasFDerivAt (fun Q : W => Q.snd) (sndL d) P := (sndL d).hasFDerivAt
  have hmid := ((hl.comp P hfst).add (hu.comp P hfst)).const_smul (1/2:ℝ)
  have h := hsnd.sub hmid
  convert h using 1
  · funext Q
    change Q.snd - (lo Q.fst + up Q.fst)/2 = Q.snd - (1/2:ℝ) • (lo Q.fst + up Q.fst)
    rw [smul_eq_mul]
    ring
  · ext v
    simp

include hρ in
/-- The height above the equator graph is Lipschitz. -/
theorem wall_lipschitz : LipschitzWith (10/7) (wl) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  have h := wall_dist hρ f g hf hg P Q
  rw [Real.dist_eq]
  have e : ((10/7 : ℝ≥0) : ℝ) = 10/7 := by norm_num
  rw [e]
  linarith

include hρ in
/-- The derivative of the height above the equator graph is Lipschitz with
the constant of the derivatives of the smoothed sheets. -/
theorem wall_fderiv_lipschitz :
    LipschitzWith (mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩) (fderiv ℝ (wl)) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [(wall_hasFDerivAt hρ f g hf hg P).fderiv, (wall_hasFDerivAt hρ f g hf hg Q).fderiv,
    dist_eq_norm]
  have hl := ((smoothedSheetHeight_spec d hρ f hf).2.2.2.1).dist_le_mul P.fst Q.fst
  have hu := ((smoothedSheetHeight_spec d hρ g hg).2.2.2.1).dist_le_mul P.fst Q.fst
  rw [dist_eq_norm] at hl hu
  have hfst : dist P.fst Q.fst ≤ dist P Q := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fst_le (P - Q)
  have hK : (0:ℝ) ≤ ((mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩ : ℝ≥0) : ℝ) :=
    NNReal.coe_nonneg _
  have hsplit : sndL d - ((1/2:ℝ) • (fderiv ℝ (lo) P.fst + fderiv ℝ (up) P.fst)).comp (fstL d) -
      (sndL d - ((1/2:ℝ) • (fderiv ℝ (lo) Q.fst + fderiv ℝ (up) Q.fst)).comp (fstL d)) =
      -(((1/2:ℝ) • ((fderiv ℝ (lo) P.fst - fderiv ℝ (lo) Q.fst) +
        (fderiv ℝ (up) P.fst - fderiv ℝ (up) Q.fst))).comp (fstL d)) := by
    ext v
    simp
    ring
  rw [hsplit, norm_neg]
  have hcomp := ContinuousLinearMap.opNorm_comp_le
    ((1/2:ℝ) • ((fderiv ℝ (lo) P.fst - fderiv ℝ (lo) Q.fst) +
      (fderiv ℝ (up) P.fst - fderiv ℝ (up) Q.fst))) (fstL d)
  have hhalf : ‖(1/2:ℝ) • ((fderiv ℝ (lo) P.fst - fderiv ℝ (lo) Q.fst) +
      (fderiv ℝ (up) P.fst - fderiv ℝ (up) Q.fst))‖ ≤
      ((mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩ : ℝ≥0) : ℝ) * dist P.fst Q.fst := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have htri := norm_add_le (fderiv ℝ (lo) P.fst - fderiv ℝ (lo) Q.fst)
      (fderiv ℝ (up) P.fst - fderiv ℝ (up) Q.fst)
    linarith
  have h1 := mul_le_mul hhalf (norm_fstL_le (d := d)) (norm_nonneg _)
    (mul_nonneg hK dist_nonneg)
  rw [mul_one] at h1
  exact hcomp.trans (h1.trans (mul_le_mul_of_nonneg_left hfst hK))

end ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.wall_lipschitz,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.wall_fderiv_lipschitz] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
