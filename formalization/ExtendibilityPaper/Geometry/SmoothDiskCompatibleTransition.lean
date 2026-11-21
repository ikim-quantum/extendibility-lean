import ExtendibilityPaper.Geometry.CompatiblePatchFunctions
import ExtendibilityPaper.Geometry.OneSidedPositivePart
import ExtendibilityPaper.Geometry.SmoothDiskEquatorSmoothingLevel
import ExtendibilityPaper.Geometry.SmoothDiskPatchMaximumComparison
import ExtendibilityPaper.Geometry.SmoothDistanceNestedComparison
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoleAgreement
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHolesAtRadius

/-!
# Regularity in the actual compatible-hole transition

The radius remains a parameter. The distance-band and gradient comparisons
are derived from the actual smoothed maximum, actual patch distances and
geometric reach. No normal-comparison certificate is assumed.
-/

noncomputable section
open Set Metric
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- At a corrected level in the transition region, the common value and
both separate smoothed distances lie in explicit small intervals. -/
theorem compatibleUpper_transition_value_bounds (ρ : ℝ) (hρ : 0 < ρ)
    {w : ℝ} {z : Ambient d}
    (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ) :
    F.smoothedPatchMaximum i ρ hρ z ∈ Icc w (w+8*ρ) ∧
      smoothDistance (F.upperPatch i) ρ hρ z ∈ Icc (w-10*ρ) (w+8*ρ) ∧
      smoothDistance (F.lowerPatch i) ρ hρ z ∈ Icc (w-2*ρ) (w+8*ρ) := by
  let u := smoothDistance (F.upperPatch i) ρ hρ z
  let l := smoothDistance (F.lowerPatch i) ρ hρ z
  let g := F.smoothedPatchMaximum i ρ hρ z
  change g-OneSidedPositivePart.cutoff (8*ρ) (l-u) = w at hlevel
  change 0 ≤ l-u ∧ l-u ≤ 8*ρ at hgap
  have hcut0 := OneSidedPositivePart.cutoff_nonneg (by positivity : 0 < 8*ρ) (l-u)
  have hcutle := (OneSidedPositivePart.cutoff_error (by positivity : 0 < 8*ρ) (l-u)).1
  rw [max_eq_right hgap.1] at hcutle
  have hm := smoothed_rawMax_bounds (F.lowerPatch i) (F.upperPatch i) ρ hρ z
  change max l u ≤ g ∧ g ≤ max l u+2*ρ at hm
  rw [max_eq_left (by linarith [hgap.1] : u ≤ l)] at hm
  change (w ≤ g ∧ g ≤ w+8*ρ) ∧ (w-10*ρ ≤ u ∧ u ≤ w+8*ρ) ∧
    (w-2*ρ ≤ l ∧ l ≤ w+8*ρ)
  constructor
  · constructor <;> linarith [hgap.2]
  constructor <;> constructor <;> linarith [hgap.1,hgap.2,hm.1,hm.2]

/-- The transition lies in the actual equator tube and in all three raw
distance bands. Its two smoothed gaps from the common equator function are
at most ten kernel radii. -/
theorem compatibleUpper_transition_bands {R w ρ : ℝ} (htame : F.IsTameBoundary R)
    (_hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ) :
    z ∈ thickening (R-ρ) (F.equator i) ∧
      z ∈ distanceLevelBand (F.equator i) w ∧
      z ∈ distanceLevelBand (F.upperPatch i) w ∧
      z ∈ distanceLevelBand (F.lowerPatch i) w ∧
      smoothDistance (F.equator i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 10*ρ ∧
      smoothDistance (F.equator i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 10*ρ := by
  obtain ⟨hg,hu,hl⟩ := F.compatibleUpper_transition_value_bounds i ρ hρ hlevel hgap
  have hraw := (abs_le.mp (F.smoothedPatchMaximum_error_le i ρ hρ z)).1
  have hL := le_max_left (infDist z (F.lowerPatch i)) (infDist z (F.upperPatch i))
  have hU := le_max_right (infDist z (F.lowerPatch i)) (infDist z (F.upperPatch i))
  have hzTube : z ∈ thickening (R-ρ) (F.equator i) := by
    rw [← F.thickening_lowerPatch_inter_upperPatch i htame (by linarith : R-ρ ≤ R)]
    exact ⟨(mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr (by linarith [hg.2]),
      (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr (by linarith [hg.2])⟩
  have heq := F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube
  have heΓ := abs_le.mp (smoothDistance_error_le (F.equator i) ρ hρ z)
  have heU := abs_le.mp (smoothDistance_error_le (F.upperPatch i) ρ hρ z)
  have heL := abs_le.mp (smoothDistance_error_le (F.lowerPatch i) ρ hρ z)
  have hm := smoothed_rawMax_bounds (F.lowerPatch i) (F.upperPatch i) ρ hρ z
  change max (smoothDistance (F.lowerPatch i) ρ hρ z) (smoothDistance (F.upperPatch i) ρ hρ z) ≤
      F.smoothedPatchMaximum i ρ hρ z ∧
    F.smoothedPatchMaximum i ρ hρ z ≤
      max (smoothDistance (F.lowerPatch i) ρ hρ z) (smoothDistance (F.upperPatch i) ρ hρ z)+2*ρ at hm
  rw [max_eq_left (by linarith [hgap.1] : smoothDistance (F.upperPatch i) ρ hρ z ≤
    smoothDistance (F.lowerPatch i) ρ hρ z)] at hm
  refine ⟨hzTube,?_,?_,?_,?_,?_⟩
  · constructor <;> linarith [hg.1,hg.2,heΓ.1,heΓ.2]
  · constructor <;> linarith [hu.1,hu.2,heU.1,heU.2]
  · constructor <;> linarith [hl.1,hl.2,heL.1,heL.2]
  · linarith [hm.2,hgap.2]
  · linarith [hm.2]

/-- Genuine reach compares the derivatives of the common function and
each patch smoothing throughout the actual transition level. -/
theorem compatibleUpper_transition_derivative_comparison {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ)
    {ε : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8) :
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z‖ ≤ ε+16*ρ/w ∧
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z‖ ≤ ε+16*ρ/w := by
  obtain ⟨hzTube,hzΓ,hzU,hzL,hgapU,hgapL⟩ :=
    F.compatibleUpper_transition_bands i htame hw hwR hρ hρw hlevel hgap
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  constructor
  · exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
      (F.isCompact_upperPatch i) R hΓ (F.upperPatch_hasReach i htame hΓ)
      (F.equator_subset_upperPatch i) hw hwR ρ hρ hρw hzΓ hzU hε hgapU (by linarith)
  · exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
      (F.isCompact_lowerPatch i) R hΓ (F.lowerPatch_hasReach i htame hΓ)
      (F.equator_subset_lowerPatch i) hw hwR ρ hρ hρw hzΓ hzL hε hgapL (by linarith)

/-- The common function has a quantitative nonzero gradient on the
transition level, derived from the unit distance gradient and smoothing error. -/
theorem compatibleUpper_transition_common_gradient {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ) :
    (7/8 : ℝ) ≤ ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z‖ := by
  obtain ⟨hzTube,hzΓ,_⟩ := F.compatibleUpper_transition_bands i htame hw hwR hρ hρw hlevel hgap
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  have herror := fderiv_smoothDistance_error_le_on_band (F.isCompact_equator i) R hΓ
    hw hwR ρ hρ hρw hzΓ
  have hzR : z ∈ thickening R (F.equator i) :=
    thickening_mono (by linarith : R-ρ ≤ R) _ hzTube
  have hd : 0 < infDist z (F.equator i) := (half_pos hw).trans_le hzΓ.1
  have hn := NearestPoint.norm_fderiv_infDist (F.isCompact_equator i) R hΓ hzR hd
  have hnorm := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (smoothDistance (F.equator i) ρ hρ) z)
    (fderiv ℝ (fun x => infDist x (F.equator i)) z))).1
  have he : 8*ρ/w ≤ (1/8 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
  rw [hn] at hnorm
  linarith

/-- The correction derivative is quantitatively small for the actual
transition. The sole cutoff input is its scalar derivative bound at this point. -/
theorem compatibleUpper_transition_correction_derivative_bound {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ)
    {ε K : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8)
    (hK : |deriv (OneSidedPositivePart.cutoff (8*ρ))
      (smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z)| ≤ K) :
    ‖fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z-
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z‖ ≤ K*(2*ε+32*ρ/w) := by
  obtain ⟨hU,hL⟩ := F.compatibleUpper_transition_derivative_comparison i htame hΓ
    hw hwR hρ hρw hlevel hgap hε hbudget
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  have hchain := CompatiblePatchFunctions.norm_fderiv_left_sub_common_le
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)
    (OneSidedPositivePart.contDiff_cutoff _) (F.contDiff_smoothedPatchMaximum i _ _)
    (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z hK
  have htri := dist_triangle (fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)
    (fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z)
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev (fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)] at htri
  have hdiff : ‖fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z-
      fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z‖ ≤ 2*ε+32*ρ/w := by
    rw [show 32*ρ/w = 16*ρ/w+16*ρ/w by ring]
    linarith
  exact hchain.trans (mul_le_mul_of_nonneg_left hdiff hK0)

/-- Individual-hole regularity on the full closed transition interval is
derived from geometry and explicit scalar budgets, including both endpoints. -/
theorem half_le_norm_fderiv_compatibleUpper_transition {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleUpperFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ∧
      smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 8*ρ)
    {ε K : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8)
    (hK : |deriv (OneSidedPositivePart.cutoff (8*ρ))
      (smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z)| ≤ K)
    (hperturb : K*(2*ε+32*ρ/w) ≤ 1/4) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z‖ := by
  have hbase := F.compatibleUpper_transition_common_gradient i htame hΓ hw hwR hρ hρw hlevel hgap
  have hcorr := (F.compatibleUpper_transition_correction_derivative_bound i htame hΓ hw hwR
    hρ hρw hlevel hgap hε hbudget hK).trans hperturb
  have hn := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z))).1
  linarith

/-- At a corrected level in the transition region, the common value and
both separate smoothed distances lie in explicit small intervals. -/
theorem compatibleLower_transition_value_bounds (ρ : ℝ) (hρ : 0 < ρ)
    {w : ℝ} {z : Ambient d}
    (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ) :
    F.smoothedPatchMaximum i ρ hρ z ∈ Icc w (w+8*ρ) ∧
      smoothDistance (F.lowerPatch i) ρ hρ z ∈ Icc (w-10*ρ) (w+8*ρ) ∧
      smoothDistance (F.upperPatch i) ρ hρ z ∈ Icc (w-2*ρ) (w+8*ρ) := by
  let u := smoothDistance (F.lowerPatch i) ρ hρ z
  let l := smoothDistance (F.upperPatch i) ρ hρ z
  let g := F.smoothedPatchMaximum i ρ hρ z
  change g-OneSidedPositivePart.cutoff (8*ρ) (l-u) = w at hlevel
  change 0 ≤ l-u ∧ l-u ≤ 8*ρ at hgap
  have hcut0 := OneSidedPositivePart.cutoff_nonneg (by positivity : 0 < 8*ρ) (l-u)
  have hcutle := (OneSidedPositivePart.cutoff_error (by positivity : 0 < 8*ρ) (l-u)).1
  rw [max_eq_right hgap.1] at hcutle
  have hm : max l u ≤ g ∧ g ≤ max l u+2*ρ := by
    simpa only [l,u,g,smoothedPatchMaximum,max_comm] using
      smoothed_rawMax_bounds (F.upperPatch i) (F.lowerPatch i) ρ hρ z
  rw [max_eq_left (by linarith [hgap.1] : u ≤ l)] at hm
  change (w ≤ g ∧ g ≤ w+8*ρ) ∧ (w-10*ρ ≤ u ∧ u ≤ w+8*ρ) ∧
    (w-2*ρ ≤ l ∧ l ≤ w+8*ρ)
  constructor
  · constructor <;> linarith [hgap.2]
  constructor <;> constructor <;> linarith [hgap.1,hgap.2,hm.1,hm.2]

/-- The transition lies in the actual equator tube and in all three raw
distance bands. Its two smoothed gaps from the common equator function are
at most ten kernel radii. -/
theorem compatibleLower_transition_bands {R w ρ : ℝ} (htame : F.IsTameBoundary R)
    (_hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ) :
    z ∈ thickening (R-ρ) (F.equator i) ∧
      z ∈ distanceLevelBand (F.equator i) w ∧
      z ∈ distanceLevelBand (F.lowerPatch i) w ∧
      z ∈ distanceLevelBand (F.upperPatch i) w ∧
      smoothDistance (F.equator i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 10*ρ ∧
      smoothDistance (F.equator i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z ≤ 10*ρ := by
  obtain ⟨hg,hu,hl⟩ := F.compatibleLower_transition_value_bounds i ρ hρ hlevel hgap
  have hraw := (abs_le.mp (F.smoothedPatchMaximum_error_le i ρ hρ z)).1
  rw [max_comm] at hraw
  have hL := le_max_left (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))
  have hU := le_max_right (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))
  have hzTube : z ∈ thickening (R-ρ) (F.equator i) := by
    rw [← F.thickening_lowerPatch_inter_upperPatch i htame (by linarith : R-ρ ≤ R),inter_comm]
    exact ⟨(mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr (by linarith [hg.2]),
      (mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr (by linarith [hg.2])⟩
  have heq := F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube
  have heΓ := abs_le.mp (smoothDistance_error_le (F.equator i) ρ hρ z)
  have heU := abs_le.mp (smoothDistance_error_le (F.lowerPatch i) ρ hρ z)
  have heL := abs_le.mp (smoothDistance_error_le (F.upperPatch i) ρ hρ z)
  have hm : max (smoothDistance (F.upperPatch i) ρ hρ z) (smoothDistance (F.lowerPatch i) ρ hρ z) ≤
      F.smoothedPatchMaximum i ρ hρ z ∧
    F.smoothedPatchMaximum i ρ hρ z ≤
      max (smoothDistance (F.upperPatch i) ρ hρ z) (smoothDistance (F.lowerPatch i) ρ hρ z)+2*ρ := by
    simpa only [smoothedPatchMaximum,max_comm] using
      smoothed_rawMax_bounds (F.upperPatch i) (F.lowerPatch i) ρ hρ z
  rw [max_eq_left (by linarith [hgap.1] : smoothDistance (F.lowerPatch i) ρ hρ z ≤
    smoothDistance (F.upperPatch i) ρ hρ z)] at hm
  refine ⟨hzTube,?_,?_,?_,?_,?_⟩
  · constructor <;> linarith [hg.1,hg.2,heΓ.1,heΓ.2]
  · constructor <;> linarith [hu.1,hu.2,heU.1,heU.2]
  · constructor <;> linarith [hl.1,hl.2,heL.1,heL.2]
  · linarith [hm.2,hgap.2]
  · linarith [hm.2]

/-- Genuine reach compares the derivatives of the common function and
each patch smoothing throughout the actual transition level. -/
theorem compatibleLower_transition_derivative_comparison {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ)
    {ε : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8) :
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z‖ ≤ ε+16*ρ/w ∧
    ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z-
      fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z‖ ≤ ε+16*ρ/w := by
  obtain ⟨hzTube,hzΓ,hzU,hzL,hgapU,hgapL⟩ :=
    F.compatibleLower_transition_bands i htame hw hwR hρ hρw hlevel hgap
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  constructor
  · exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
      (F.isCompact_lowerPatch i) R hΓ (F.lowerPatch_hasReach i htame hΓ)
      (F.equator_subset_lowerPatch i) hw hwR ρ hρ hρw hzΓ hzU hε hgapU (by linarith)
  · exact fderiv_smoothDistance_nested_le_of_smooth_gap (F.isCompact_equator i)
      (F.isCompact_upperPatch i) R hΓ (F.upperPatch_hasReach i htame hΓ)
      (F.equator_subset_upperPatch i) hw hwR ρ hρ hρw hzΓ hzL hε hgapL (by linarith)

/-- The common function has a quantitative nonzero gradient on the
transition level, derived from the unit distance gradient and smoothing error. -/
theorem compatibleLower_transition_common_gradient {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ) :
    (7/8 : ℝ) ≤ ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z‖ := by
  obtain ⟨hzTube,hzΓ,_⟩ := F.compatibleLower_transition_bands i htame hw hwR hρ hρw hlevel hgap
  rw [F.fderiv_smoothedPatchMaximum_eq_smoothEquator i htame hρ hzTube]
  have herror := fderiv_smoothDistance_error_le_on_band (F.isCompact_equator i) R hΓ
    hw hwR ρ hρ hρw hzΓ
  have hzR : z ∈ thickening R (F.equator i) :=
    thickening_mono (by linarith : R-ρ ≤ R) _ hzTube
  have hd : 0 < infDist z (F.equator i) := (half_pos hw).trans_le hzΓ.1
  have hn := NearestPoint.norm_fderiv_infDist (F.isCompact_equator i) R hΓ hzR hd
  have hnorm := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (smoothDistance (F.equator i) ρ hρ) z)
    (fderiv ℝ (fun x => infDist x (F.equator i)) z))).1
  have he : 8*ρ/w ≤ (1/8 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
  rw [hn] at hnorm
  linarith

/-- The correction derivative is quantitatively small for the actual
transition. The sole cutoff input is its scalar derivative bound at this point. -/
theorem compatibleLower_transition_correction_derivative_bound {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ)
    {ε K : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8)
    (hK : |deriv (OneSidedPositivePart.cutoff (8*ρ))
      (smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z)| ≤ K) :
    ‖fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z-
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z‖ ≤ K*(2*ε+32*ρ/w) := by
  obtain ⟨hU,hL⟩ := F.compatibleLower_transition_derivative_comparison i htame hΓ
    hw hwR hρ hρw hlevel hgap hε hbudget
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  have hchain := CompatiblePatchFunctions.norm_fderiv_left_sub_common_le
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.lowerPatch i) ρ hρ) (smoothDistance (F.upperPatch i) ρ hρ)
    (OneSidedPositivePart.contDiff_cutoff _) (F.contDiff_smoothedPatchMaximum i _ _)
    (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z hK
  have htri := dist_triangle (fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)
    (fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z)
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev (fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z)] at htri
  have hdiff : ‖fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z-
      fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z‖ ≤ 2*ε+32*ρ/w := by
    rw [show 32*ρ/w = 16*ρ/w+16*ρ/w by ring]
    linarith
  exact hchain.trans (mul_le_mul_of_nonneg_left hdiff hK0)

/-- Individual-hole regularity on the full closed transition interval is
derived from geometry and explicit scalar budgets, including both endpoints. -/
theorem half_le_norm_fderiv_compatibleLower_transition {R w ρ : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : Ambient d} (hlevel : F.compatibleLowerFunctionAtRadius i ρ hρ z = w)
    (hgap : 0 ≤ smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ∧
      smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z ≤ 8*ρ)
    {ε K : ℝ} (hε : 0 ≤ ε) (hbudget : 12*ρ ≤ ε^2*w/8)
    (hK : |deriv (OneSidedPositivePart.cutoff (8*ρ))
      (smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z)| ≤ K)
    (hperturb : K*(2*ε+32*ρ/w) ≤ 1/4) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z‖ := by
  have hbase := F.compatibleLower_transition_common_gradient i htame hΓ hw hwR hρ hρw hlevel hgap
  have hcorr := (F.compatibleLower_transition_correction_derivative_bound i htame hΓ hw hwR
    hρ hρw hlevel hgap hε hbudget hK).trans hperturb
  have hn := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z)
    (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z))).1
  linarith

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_compatibleUpperFunctionAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpper_transition_value_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpper_transition_bands,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpper_transition_derivative_comparison,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpper_transition_common_gradient,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpper_transition_correction_derivative_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_le_norm_fderiv_compatibleUpper_transition,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLower_transition_value_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLower_transition_bands,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLower_transition_derivative_comparison,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLower_transition_common_gradient,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLower_transition_correction_derivative_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_le_norm_fderiv_compatibleLower_transition] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
