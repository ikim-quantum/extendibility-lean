import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHoles
import ExtendibilityPaper.Geometry.SmoothDistanceNormalGraph

/-! # Outward crossings of the actual compatible-hole levels

At the fixed, proved smoothing radius, each corrected defining function
has a positive derivative along every patch-distance normal ray at each
crossing. The comparison is derived in all three cutoff regimes.
-/
noncomputable section
open Set Metric
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

private theorem smoothDistance_normal_ge_seven_sixteenths
    {d : ℕ} {S : Set (Ambient d)} (hS : IsCompact S) (R : ℝ)
    (hreach : HasReach S R) {w : ℝ} (hw : 0<w) (hwR : w≤R/4)
    {x : Ambient d} (hx : infDist x S=w) (ρ : ℝ) (hρ : 0<ρ)
    (hρw : ρ≤w/256) {t : ℝ} (ht : |t|≤16*ρ) :
    (7/16 : ℝ)≤fderiv ℝ (smoothDistance S ρ hρ)
      (x+t • NearestPoint.levelNormal hS R w x)
      (NearestPoint.levelNormal hS R w x) := by
  let n := NearestPoint.levelNormal hS R w x
  let z := x+t • n
  have hn : ‖n‖=1 := NearestPoint.norm_levelNormal hS R hw (by linarith) hx
  have hne : n=NearestPoint.distanceNormal hS R x := by
    simp only [n,NearestPoint.levelNormal,NearestPoint.distanceNormal,hx]
  have hdist : dist z x=|t| := by
    simp only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have hz : z∈closedBall x (w/16) := mem_closedBall.mpr (hdist.trans_le (by linarith))
  have hb := NearestPoint.fderiv_infDist_vertical_ge_half hS R hreach hw hwR hx
    (closedBall_subset_closedBall (by linarith : w/16≤w/8) hz)
  rw [←hne] at hb
  have he := fderiv_smoothDistance_error_le hS R hreach hw hwR hx ρ hρ (by linarith) hz
  have heval := (fderiv ℝ (smoothDistance S ρ hρ) z-
    fderiv ℝ (fun y => infDist y S) z).le_opNorm n
  rw [hn,mul_one] at heval
  have he' : |fderiv ℝ (smoothDistance S ρ hρ) z n-
      fderiv ℝ (fun y => infDist y S) z n|≤4*ρ/w := heval.trans he
  have hs : 4*ρ/w≤1/16 := (div_le_iff₀ hw).mpr (by linarith)
  have hlo := (abs_le.mp (he'.trans hs)).1
  change (7/16 : ℝ)≤fderiv ℝ (smoothDistance S ρ hρ) z n
  linarith

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0<w) (hwR : w≤R/8)

private theorem gradientTolerance_le : CompatibleSmoothingScale.gradientTolerance≤1/32 := by
  have hK := CompatibleSmoothingScale.derivativeBound_pos
  unfold CompatibleSmoothingScale.gradientTolerance
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

include htame hΓ hw hwR in
private theorem common_sub_upper_of_nonpos {ρ : ℝ} (hρ : 0<ρ) (hρw : ρ≤w/64)
    {z : Ambient d} (hz : F.smoothedPatchMaximum i ρ hρ z=w)
    (hgap : smoothDistance (F.lowerPatch i) ρ hρ z-
      smoothDistance (F.upperPatch i) ρ hρ z≤0)
    {ε : ℝ} (hε : 0≤ε) (hbudget : 12*ρ≤ε^2*w/8) :
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z‖≤ε+16*ρ/w := by
  have hzTube := F.smoothedPatchMaximum_level_mem_equatorTube i htame hwR hρ hρw hz
  have heq := F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube
  have hm := smoothed_rawMax_bounds (F.lowerPatch i) (F.upperPatch i) ρ hρ z
  change max (smoothDistance (F.lowerPatch i) ρ hρ z)
    (smoothDistance (F.upperPatch i) ρ hρ z)≤F.smoothedPatchMaximum i ρ hρ z ∧
    F.smoothedPatchMaximum i ρ hρ z≤max (smoothDistance (F.lowerPatch i) ρ hρ z)
      (smoothDistance (F.upperPatch i) ρ hρ z)+2*ρ at hm
  rw [max_eq_right (by linarith : smoothDistance (F.lowerPatch i) ρ hρ z≤
    smoothDistance (F.upperPatch i) ρ hρ z),hz] at hm
  have heΓ := abs_le.mp (smoothDistance_error_le (F.equator i) ρ hρ z)
  have heP := abs_le.mp (smoothDistance_error_le (F.upperPatch i) ρ hρ z)
  have hzΓ : z∈distanceLevelBand (F.equator i) w := by
    rw [hz] at heq
    constructor <;> linarith [heΓ.1,heΓ.2]
  have hzP : z∈distanceLevelBand (F.upperPatch i) w := by
    constructor <;> linarith [hm.1,hm.2,heP.1,heP.2]
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
    (F.isCompact_upperPatch i) R hΓ (F.upperPatch_hasReach i htame hΓ)
    (F.equator_subset_upperPatch i) hw hwR ρ hρ hρw hzΓ hzP hε
    (show smoothDistance (F.equator i) ρ hρ z-
      smoothDistance (F.upperPatch i) ρ hρ z≤2*ρ by linarith [hm.2]) (by linarith)

include htame hΓ hwR in
/-- The corrected derivative stays close to its own patch-distance derivative
on the whole literal level, including both endpoints of the cutoff transition. -/
theorem norm_fderiv_regularCompatibleUpper_sub_patch_le {z : Ambient d}
    (hz : F.regularCompatibleUpperFunction i w hw z=w) :
    ‖fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z-
      fderiv ℝ (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z‖≤(5/16 : ℝ) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  obtain ⟨hρw,hbudget,hperturb⟩ := CompatibleSmoothingScale.budgets hw
  have hρsmall : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have hratio : 16*ρ/w≤1/256 := (div_le_iff₀ hw).mpr (by linarith)
  have he : CompatibleSmoothingScale.gradientTolerance≤1/32 := gradientTolerance_le
  change F.compatibleUpperFunctionAtRadius i ρ hρ z=w at hz
  change ‖fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z-
    fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z‖≤(5/16 : ℝ)
  by_cases hn : smoothDistance (F.lowerPatch i) ρ hρ z-
      smoothDistance (F.upperPatch i) ρ hρ z≤0
  · rw [F.fderiv_compatibleUpperFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn]
    have hc := (F.compatibleUpperFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn).symm.trans hz
    have hd := common_sub_upper_of_nonpos F i htame hΓ hw hwR hρ hρw hc hn
      CompatibleSmoothingScale.gradientTolerance_pos.le hbudget
    linarith
  · by_cases hg : 8*ρ≤smoothDistance (F.lowerPatch i) ρ hρ z-
        smoothDistance (F.upperPatch i) ρ hρ z
    · rw [F.fderiv_compatibleUpperFunctionAtRadius_eq_original_of_gap i ρ hρ hg]
      simp only [sub_self,norm_zero]
      norm_num
    · have hgap := And.intro (lt_of_not_ge hn).le (lt_of_not_ge hg).le
      have hc := (F.compatibleUpper_transition_correction_derivative_bound i htame hΓ hw hwR
        hρ hρw hz hgap CompatibleSmoothingScale.gradientTolerance_pos.le hbudget
        (CompatibleSmoothingScale.derivative_cutoff_le (by positivity) _)).trans hperturb
      have hp := (F.compatibleUpper_transition_derivative_comparison i htame hΓ hw hwR
        hρ hρw hz hgap CompatibleSmoothingScale.gradientTolerance_pos.le hbudget).1
      have htri := dist_triangle (fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z)
        (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)
        (fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z)
      simp only [dist_eq_norm] at htri
      linarith

include htame hΓ hwR in
/-- Every crossing within sixteen actual smoothing radii is outward, with a
uniform positive derivative in the ORIGINAL patch-distance normal direction. -/
theorem fderiv_regularCompatibleUpper_normal_ge_eighth {x : Ambient d}
    (hx : infDist x (F.upperPatch i)=w) {t : ℝ}
    (ht : |t|≤16*CompatibleSmoothingScale.radius w)
    (hz : F.regularCompatibleUpperFunction i w hw
      (x+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)=w) :
    (1/8 : ℝ)≤fderiv ℝ (F.regularCompatibleUpperFunction i w hw)
      (x+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)
      (NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x) := by
  let n := NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x
  let z := x+t • n
  have hn : ‖n‖=1 := NearestPoint.norm_levelNormal (F.isCompact_upperPatch i) R hw (by linarith) hx
  have hb := smoothDistance_normal_ge_seven_sixteenths (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) hx
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
    (by linarith [CompatibleSmoothingScale.radius_le hw.le]) ht
  have hc := F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz
  have heval := (fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z-
    fderiv ℝ (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
      (CompatibleSmoothingScale.radius_pos hw)) z).le_opNorm n
  rw [hn,mul_one] at heval
  have he : |fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z n-
      fderiv ℝ (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z n|≤(5/16 : ℝ) := heval.trans hc
  have hlo := (abs_le.mp he).1
  change (1/8 : ℝ)≤fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z n
  linarith

include htame hΓ hw hwR in
private theorem common_sub_lower_of_nonpos {ρ : ℝ} (hρ : 0<ρ) (hρw : ρ≤w/64)
    {z : Ambient d} (hz : F.smoothedPatchMaximum i ρ hρ z=w)
    (hgap : smoothDistance (F.upperPatch i) ρ hρ z-
      smoothDistance (F.lowerPatch i) ρ hρ z≤0)
    {ε : ℝ} (hε : 0≤ε) (hbudget : 12*ρ≤ε^2*w/8) :
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z‖≤ε+16*ρ/w := by
  have hzTube := F.smoothedPatchMaximum_level_mem_equatorTube i htame hwR hρ hρw hz
  have heq := F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube
  have hm : max (smoothDistance (F.upperPatch i) ρ hρ z)
      (smoothDistance (F.lowerPatch i) ρ hρ z)≤F.smoothedPatchMaximum i ρ hρ z ∧
      F.smoothedPatchMaximum i ρ hρ z≤max (smoothDistance (F.upperPatch i) ρ hρ z)
        (smoothDistance (F.lowerPatch i) ρ hρ z)+2*ρ := by
    simpa only [smoothedPatchMaximum,max_comm] using
      smoothed_rawMax_bounds (F.upperPatch i) (F.lowerPatch i) ρ hρ z
  rw [max_eq_right (by linarith : smoothDistance (F.upperPatch i) ρ hρ z≤
    smoothDistance (F.lowerPatch i) ρ hρ z),hz] at hm
  have heΓ := abs_le.mp (smoothDistance_error_le (F.equator i) ρ hρ z)
  have heP := abs_le.mp (smoothDistance_error_le (F.lowerPatch i) ρ hρ z)
  have hzΓ : z∈distanceLevelBand (F.equator i) w := by
    rw [hz] at heq
    constructor <;> linarith [heΓ.1,heΓ.2]
  have hzP : z∈distanceLevelBand (F.lowerPatch i) w := by
    constructor <;> linarith [hm.1,hm.2,heP.1,heP.2]
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
    (F.isCompact_lowerPatch i) R hΓ (F.lowerPatch_hasReach i htame hΓ)
    (F.equator_subset_lowerPatch i) hw hwR ρ hρ hρw hzΓ hzP hε
    (show smoothDistance (F.equator i) ρ hρ z-
      smoothDistance (F.lowerPatch i) ρ hρ z≤2*ρ by linarith [hm.2]) (by linarith)

include htame hΓ hwR in
/-- The corrected derivative stays close to its own patch-distance derivative
on the whole literal level, including both endpoints of the cutoff transition. -/
theorem norm_fderiv_regularCompatibleLower_sub_patch_le {z : Ambient d}
    (hz : F.regularCompatibleLowerFunction i w hw z=w) :
    ‖fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z-
      fderiv ℝ (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z‖≤(5/16 : ℝ) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  obtain ⟨hρw,hbudget,hperturb⟩ := CompatibleSmoothingScale.budgets hw
  have hρsmall : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have hratio : 16*ρ/w≤1/256 := (div_le_iff₀ hw).mpr (by linarith)
  have he : CompatibleSmoothingScale.gradientTolerance≤1/32 := gradientTolerance_le
  change F.compatibleLowerFunctionAtRadius i ρ hρ z=w at hz
  change ‖fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z-
    fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z‖≤(5/16 : ℝ)
  by_cases hn : smoothDistance (F.upperPatch i) ρ hρ z-
      smoothDistance (F.lowerPatch i) ρ hρ z≤0
  · rw [F.fderiv_compatibleLowerFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn]
    have hc := (F.compatibleLowerFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn).symm.trans hz
    have hd := common_sub_lower_of_nonpos F i htame hΓ hw hwR hρ hρw hc hn
      CompatibleSmoothingScale.gradientTolerance_pos.le hbudget
    linarith
  · by_cases hg : 8*ρ≤smoothDistance (F.upperPatch i) ρ hρ z-
        smoothDistance (F.lowerPatch i) ρ hρ z
    · rw [F.fderiv_compatibleLowerFunctionAtRadius_eq_original_of_gap i ρ hρ hg]
      simp only [sub_self,norm_zero]
      norm_num
    · have hgap := And.intro (lt_of_not_ge hn).le (lt_of_not_ge hg).le
      have hc := (F.compatibleLower_transition_correction_derivative_bound i htame hΓ hw hwR
        hρ hρw hz hgap CompatibleSmoothingScale.gradientTolerance_pos.le hbudget
        (CompatibleSmoothingScale.derivative_cutoff_le (by positivity) _)).trans hperturb
      have hp := (F.compatibleLower_transition_derivative_comparison i htame hΓ hw hwR
        hρ hρw hz hgap CompatibleSmoothingScale.gradientTolerance_pos.le hbudget).1
      have htri := dist_triangle (fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z)
        (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)
        (fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z)
      simp only [dist_eq_norm] at htri
      linarith

include htame hΓ hwR in
/-- Every crossing within sixteen actual smoothing radii is outward, with a
uniform positive derivative in the ORIGINAL patch-distance normal direction. -/
theorem fderiv_regularCompatibleLower_normal_ge_eighth {x : Ambient d}
    (hx : infDist x (F.lowerPatch i)=w) {t : ℝ}
    (ht : |t|≤16*CompatibleSmoothingScale.radius w)
    (hz : F.regularCompatibleLowerFunction i w hw
      (x+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)=w) :
    (1/8 : ℝ)≤fderiv ℝ (F.regularCompatibleLowerFunction i w hw)
      (x+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)
      (NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x) := by
  let n := NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x
  let z := x+t • n
  have hn : ‖n‖=1 := NearestPoint.norm_levelNormal (F.isCompact_lowerPatch i) R hw (by linarith) hx
  have hb := smoothDistance_normal_ge_seven_sixteenths (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) hx
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
    (by linarith [CompatibleSmoothingScale.radius_le hw.le]) ht
  have hc := F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz
  have heval := (fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z-
    fderiv ℝ (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
      (CompatibleSmoothingScale.radius_pos hw)) z).le_opNorm n
  rw [hn,mul_one] at heval
  have he : |fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z n-
      fderiv ℝ (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z n|≤(5/16 : ℝ) := heval.trans hc
  have hlo := (abs_le.mp he).1
  change (1/8 : ℝ)≤fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z n
  linarith

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_regularCompatibleUpper_sub_patch_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_regularCompatibleLower_sub_patch_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_regularCompatibleUpper_normal_ge_eighth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_regularCompatibleLower_normal_ge_eighth] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
