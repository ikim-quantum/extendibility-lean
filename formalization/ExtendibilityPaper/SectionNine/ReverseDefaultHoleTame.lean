import ExtendibilityPaper.SectionNine.ReverseArmMetricDiskRegular
import ExtendibilityPaper.Geometry.SmoothDistanceGlobalDerivative
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier

/-! A uniform two-sided tame radius for the very same clipped cap that the
slab-width isotopy identifies as a disk in Theorem 9.13. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open _root_.ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm
  ReverseCompletedArmTameness ReverseArmPhysicalDefiners

/-- Fraction of the physical thickness available for a normal tube of each
hole. Kernel derivative constants only depend on the dimension. -/
def holeTameFactor (d : ℕ) : ℝ :=
  1/(32*(1024*(mollifierSecondDerivativeConstant d : ℝ)+20*(smoothMaximumDerivativeConstant : ℝ)+1))

theorem holeTameFactor_pos (d : ℕ) : 0 < holeTameFactor d := by
  unfold holeTameFactor
  positivity

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (n : Ambient d) (hn : ‖n‖ = 1)
  (ν : F.toImmersedRegion.UnitNormal) {R : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
  (curv : F.toImmersedRegion.CurvatureBound ν R) (reach : HasReach (nearPatch F n) R)
  {a : ℝ} (ha : 0 < a)

include hn ν tube curv reach in
/-- Every smooth disk parametrization of the physical clipped hole is
two-sided tame at the same fixed fraction of its thickness. -/
theorem defaultHole_isTame (hR : 12*a ≤ R) (G : SmoothDiskEmbedding d)
    (hG : G.image = defaultHole F n a ha) : G.IsTameBoundary (holeTameFactor d*a) := by
  let K : ℝ := mollifierSecondDerivativeConstant d
  let C : ℝ := smoothMaximumDerivativeConstant
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  let M := Real.toNNReal ((1024*K+4*C+1)/a)
  have hM : (M : ℝ) = (1024*K+4*C+1)/a := Real.coe_toNNReal _ (by positivity)
  let U := capFunctional F n a ha
  let V := slabFunctional F a
  have uSmooth := contDiff_capFunctional F n ha
  have vSmooth := contDiff_slabFunctional F ν tube curv ha hR
  have LU : LipschitzWith 1 U := by
    intro x y
    simpa [U,capFunctional,edist_dist,dist_sub_right] using
      (lipschitz_smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x y)
  have profile := slabProfile_isSlabProfile (η:=a) (b₀:=a) (ℓ:=1) ha one_pos
  have LV : LipschitzWith 1 V := by
    simpa [V,slabFunctional] using lipschitzWith_slabDefiner F profile
  have MU : LipschitzWith M (fderiv ℝ U) := by
    have eq : fderiv ℝ U = fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha)) :=
      funext fun _ => fderiv_sub_const _
    rw [eq]
    apply (lipschitz_fderiv_smoothDistance_global _ _ (capKernel_pos ha)).weaken
    rw [← NNReal.coe_le_coe]
    change K/(a/1024) ≤ (M : ℝ)
    rw [hM]
    field_simp
    nlinarith
  have MV : LipschitzWith M (fderiv ℝ V) := by
    have h := lipschitzWith_fderiv_slabDefiner F ν tube curv profile (by linarith)
      (by linarith : 1*(a+3*a) ≤ R/2)
    apply h.weaken
    have hRpos : 0 < R := by linarith
    rw [← NNReal.coe_le_coe,hM]
    simp only [slabConstant,NNReal.coe_add,NNReal.coe_div,NNReal.coe_ofNat,
      Real.coe_toNNReal _ hRpos.le,inv_one,Real.toNNReal_one,mul_one,
      slabProfileConstant_coe ha zero_lt_one,one_pow,one_mul]
    have hr : 2/R ≤ 1/a := (div_le_div_iff₀ hRpos ha).mpr (by linarith)
    change 4*C/a+2/R ≤ _
    calc
      _ ≤ 4*C/a+1/a := by linarith
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le
  have grad (x) (hx : defaultFunctional F n a ha x = 0) :
      1/8 ≤ ‖fderiv ℝ (defaultFunctional F n a ha) x‖ := by
    rw [← clipFunctional_zero] at hx ⊢
    exact clip_gradient F n hn ν tube curv reach ha hR le_rfl hx
  have frontierEq : range G.boundaryMap = {x | defaultFunctional F n a ha x = 0} := by
    rw [G.boundaryMap_range_eq_frontier,hG,defaultHole_eq]
    apply SmoothLevel.frontier_closedSublevel (roundedMax_contDiff uSmooth vSmooth).continuous
    intro x hx
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/8).trans_le (grad x hx))
  have tame := ReverseArmWallAscent.isTameBoundary_of_roundedMax_gradient G
    (clipWidth_pos ha) uSmooth vSmooth LU LV MU MV (by norm_num) (by norm_num : (0:ℝ) < 1/8)
    grad frontierEq
  convert tame using 1
  rw [roundingConstant_coe (clipWidth_pos ha),hM]
  change 1/(32*(1024*K+20*C+1))*a = (1/8)/(4*((1024*K+4*C+1)/a+2*C*(1:ℝ)^2/(a/8)))
  have hp : 0 < 1024*K+20*C+1 := by positivity
  field_simp
  ring

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.defaultHole_isTame do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the uniform physical hole bound"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.defaultHole_isTame
