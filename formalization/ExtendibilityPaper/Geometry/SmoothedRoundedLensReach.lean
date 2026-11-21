import ExtendibilityPaper.Geometry.SmoothedRoundedLens
import ExtendibilityPaper.Geometry.RoundedGraphLensDerivativeBounds
import ExtendibilityPaper.Geometry.RegularLevelLocalReach

/-! # Genuine reach of the constructed smoothed rounded lens

All bounds refer to the literal defining function constructed from the raw
half-Lipschitz sheets. Compactness, regularity and normal-strip injectivity
are conclusions, with no rounded-surface certificate among the assumptions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff NNReal InnerProductSpace
namespace ExtendibilityPaper.Geometry

private theorem diskSide_derivative_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (hg : ContDiff ℝ ∞ g)
    {z : E} (hz : z∈closedBall (g 0) (3/2)) :
    ‖fderiv ℝ (nearIdentityDiskDefiningFunction g h) z‖≤12 := by
  rw [nearIdentityDiskDefiningFunction_fderiv h hg,norm_smul]
  have hh := ContinuousLinearMap.opNorm_comp_le
    (innerSL ℝ (nearIdentityInverse g h z)) (fderiv ℝ (nearIdentityInverse g h) z)
  rw [innerSL_apply_norm] at hh
  have hb := hh.trans (mul_le_mul (nearIdentityInverse_norm_le_three h hz)
    (nearIdentityInverse_derivative_bound h z) (norm_nonneg _) (by norm_num : (0:ℝ)≤3))
  norm_num
  linarith

/-- Explicit derivative Lipschitz constant, fixed before any state data. -/
def smoothedRoundedLensDerivativeConstant (d : ℕ) (ρ η : ℝ) (hρ : 0<ρ) (hη : 0<η) : ℝ≥0 :=
  148*(2*smoothMaximumDerivativeConstant/⟨η,hη.le⟩)+
    (8+48*(mollifierSecondDerivativeConstant d/(2*⟨ρ,hρ.le⟩)))+
    mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩

theorem smoothedRoundedLensDerivativeConstant_pos (d : ℕ) {ρ η : ℝ}
    (hρ : 0<ρ) (hη : 0<η) :
    0<(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ) := by
  unfold smoothedRoundedLensDerivativeConstant
  positivity

/-- A positive dimension-only coefficient for simultaneous smoothing and rounding. -/
def smoothedRoundedLensReachCoefficient (d : ℕ) : ℝ :=
  1/(10*(296*(smoothMaximumDerivativeConstant:ℝ)+25*(mollifierSecondDerivativeConstant d:ℝ)+8))

theorem smoothedRoundedLensReachCoefficient_pos (d : ℕ) :
    0<smoothedRoundedLensReachCoefficient d := by
  unfold smoothedRoundedLensReachCoefficient
  positivity

theorem smoothedRoundedLens_scaledRadius_le (d : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ≤1) :
    smoothedRoundedLensReachCoefficient d*ρ ≤
      1/(10*(smoothedRoundedLensDerivativeConstant d ρ ρ hρ hρ:ℝ)) := by
  have hM := smoothedRoundedLensDerivativeConstant_pos d hρ hρ
  unfold smoothedRoundedLensReachCoefficient
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he : ρ*(smoothedRoundedLensDerivativeConstant d ρ ρ hρ hρ:ℝ)=
      296*(smoothMaximumDerivativeConstant:ℝ)+25*(mollifierSecondDerivativeConstant d:ℝ)+8*ρ := by
    change ρ*(148*(2*(smoothMaximumDerivativeConstant:ℝ)/ρ)+
      (8+48*((mollifierSecondDerivativeConstant d:ℝ)/(2*ρ)))+
      (mollifierSecondDerivativeConstant d:ℝ)/ρ)=_
    field_simp
    ring
  nlinarith

variable {d : ℕ} {ρ : ℝ} (hρ : 0<ρ)
variable {f g : Ambient d → Ambient d×ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- Actual derivative control on a convex physical cylinder containing every
chord of the rounded zero level. -/
theorem smoothedRoundedLensFunction_derivative_lipschitzOn {η : ℝ} (hη : 0<η) (b : ℝ) :
    LipschitzOnWith (smoothedRoundedLensDerivativeConstant d ρ η hρ hη)
      (fderiv ℝ (smoothedRoundedLensFunction d ρ hρ f g hf hg η b))
      (graphLensCylinder (closedBall (smoothedSheetBase d ρ f 0) (3/2))) := by
  apply roundedGraphLensFunction_derivative_lipschitzOn hη b
    ((smoothedLensSide_contDiff d ρ hρ f hf).differentiable (by simp))
    ((smoothedSheetHeight_spec d hρ f hf).1.differentiable (by simp))
    ((smoothedSheetHeight_spec d hρ g hg).1.differentiable (by simp)) (convex_closedBall _ _)
  · intro x hx
    exact diskSide_derivative_norm _
      (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)) hx
  · intro x _
    exact norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (smoothedSheetHeight_spec d hρ f hf).2.1
  · intro x _
    exact norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (smoothedSheetHeight_spec d hρ g hg).2.1
  · exact nearIdentityDiskDefiningFunction_derivative_lipschitzOn _
      (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf))
      (smoothNearIdentityAtScale_fderiv_lipschitz d hρ (diskSheetBase_lipschitz_deviation hf))
  · exact (smoothedSheetHeight_spec d hρ f hf).2.2.2.1.lipschitzOnWith
  · exact (smoothedSheetHeight_spec d hρ g hg).2.2.2.1.lipschitzOnWith

/-- The complete zero level lies in the physical cylinder on which the
actual derivative was controlled. -/
theorem smoothedRoundedLens_level_subset_cylinder {η : ℝ} (hη : 0<η) (b : ℝ) :
    {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0} ⊆
      graphLensCylinder (closedBall (smoothedSheetBase d ρ f 0) (3/2)) := by
  intro p hp
  have hside := (roundedGraphLensFunction_constraints hη b (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg) p).1
  have hz : smoothedLensSide d ρ hρ f hf p.fst≤0 := hside.trans hp.le
  exact nearIdentity_image_closedBall_subset
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ (diskSheetBase_lipschitz_deviation hf))
    ((smoothedLensSide_nonpos_iff d ρ hρ f hf p.fst).mp hz)

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)

include hfg horder

/-- Genuine nearest-point uniqueness for the actual constructed rounded level. -/
theorem smoothedRoundedLens_unique_nearest {η b : ℝ} (hη : 0<η)
    (hηsmall : η≤1/8) (hb : 4*η≤b) :
    ∀ z∈thickening (1/(10*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)))
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0},
      ∃! y, smoothedRoundedLensFunction d ρ hρ f g hf hg η b y=0 ∧
        dist z y=infDist z {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0} := by
  have hh := SmoothLevel.regularLevelLocal_unique_nearest
    (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b)
    (smoothedRoundedLensFunction_derivative_lipschitzOn hρ hf hg hη b)
    (convex_graphLensCylinder (convex_closedBall _ _))
    (smoothedRoundedLens_level_subset_cylinder hρ hf hg hη b)
    (by norm_num : (0:ℝ)<1/5) (smoothedRoundedLensDerivativeConstant_pos d hρ hη)
    (isCompact_smoothedRoundedLens_level hρ hf hg hfg horder hη (by linarith))
    (smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb)
  have he : (1/5:ℝ)/(2*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)) =
      1/(10*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)) := by ring
  simpa only [he] using hh

/-- The same actual normal field has an injective two-sided normal strip. -/
theorem smoothedRoundedLens_normalMap_injOn {η b : ℝ} (hη : 0<η)
    (hηsmall : η≤1/8) (hb : 4*η≤b) :
    InjOn (NormalTube.normalMap
      (Subtype.val : {p : WithLp 2 (Ambient d×ℝ) // smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0} → _)
      (fun p => SmoothLevel.normal (smoothedRoundedLensFunction d ρ hρ f g hf hg η b) p.val))
      (univ ×ˢ Ioo (-(1/(20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ))))
        (1/(20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)))) := by
  have hh := SmoothLevel.regularLevelLocal_normalMap_injOn
    ((smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).differentiable (by simp))
    (smoothedRoundedLensFunction_derivative_lipschitzOn hρ hf hg hη b)
    (convex_graphLensCylinder (convex_closedBall _ _))
    (smoothedRoundedLens_level_subset_cylinder hρ hf hg hη b)
    (by norm_num : (0:ℝ)<1/5) (smoothedRoundedLensDerivativeConstant_pos d hρ hη)
    (smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb)
  have he : (1/5:ℝ)/(4*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)) =
      1/(20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ)) := by ring
  simpa only [he] using hh
/-- Taking the rounding scale equal to the smoothing scale gives a
positive dimension-only reach coefficient times that scale. -/
theorem smoothedRoundedLens_scaled_unique_nearest {b : ℝ}
    (hρsmall : ρ≤1/8) (hb : 4*ρ≤b) :
    ∀ z∈thickening (smoothedRoundedLensReachCoefficient d*ρ)
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg ρ b p=0},
      ∃! y, smoothedRoundedLensFunction d ρ hρ f g hf hg ρ b y=0 ∧
        dist z y=infDist z {p | smoothedRoundedLensFunction d ρ hρ f g hf hg ρ b p=0} := by
  intro z hz
  apply smoothedRoundedLens_unique_nearest hρ hf hg hfg horder hρ hρsmall hb z
  exact thickening_mono (smoothedRoundedLens_scaledRadius_le d hρ (by linarith)) _ hz

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothedRoundedLensReachCoefficient_pos,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_scaled_unique_nearest,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensDerivativeConstant_pos,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensFunction_derivative_lipschitzOn,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_level_subset_cylinder,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_unique_nearest,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_normalMap_injOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
