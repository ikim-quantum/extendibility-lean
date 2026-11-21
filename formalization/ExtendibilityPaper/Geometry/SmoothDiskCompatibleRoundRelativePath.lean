import ExtendibilityPaper.Geometry.SmoothDiskCompatibleRoundificationAllWidths
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTube
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath

/-! Actual corrected hemisphere holes admit prescribed-scale round paths
through the full allowed width range. Their initial tube and curvature
estimates are derived from the original boundary tameness and equator reach.
The outer sphere can be chosen after both paths' thresholds.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w Q : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (hw : 0<w) (hwR : w≤R/8)
  (hQ : 0<Q) (hQtube : Q≤regularCompatibleTubeRadius d w) (c : Ambient d)

include htame hΓ hwR hQ hQtube in
theorem regularCompatibleUpper_roundRelativePaths :
    SmoothRoundIsotopy.HasPrescribedRelativePaths
      (F.regularCompatibleUpperFunction i w hw)
      (F.contDiff_regularCompatibleUpperFunction i w hw) w Q c
      (fun z hz => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
        (F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz)) := by
  apply SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer
    (F.regularCompatibleUpperFunction i w hw)
    (F.contDiff_regularCompatibleUpperFunction i w hw) _ hQ
  · apply (F.regularCompatibleUpper_normalMap_injOn i htame hΓ hw hwR).mono
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,⟨(neg_le_neg hQtube).trans_lt ht.1,ht.2.trans_le hQtube⟩⟩
  · intro z hz v _
    have hb : Q*‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw)) z‖≤1 :=
      (mul_le_mul_of_nonneg_right hQtube (norm_nonneg _)).trans
        (F.regularCompatibleUpper_curvature_bound i htame hΓ hw hwR hz)
    calc
      _ ≤ Q*(‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw)) z‖*‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hQ.le
      _ = (Q*‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw)) z‖)*‖v‖ := by ring
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  · exact ((F.regularCompatibleHoles_roundifiable i htame hΓ hw hwR c).1)

include htame hΓ hwR hQ hQtube in
theorem regularCompatibleLower_roundRelativePaths :
    SmoothRoundIsotopy.HasPrescribedRelativePaths
      (F.regularCompatibleLowerFunction i w hw)
      (F.contDiff_regularCompatibleLowerFunction i w hw) w Q c
      (fun z hz => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
        (F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz)) := by
  apply SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer
    (F.regularCompatibleLowerFunction i w hw)
    (F.contDiff_regularCompatibleLowerFunction i w hw) _ hQ
  · apply (F.regularCompatibleLower_normalMap_injOn i htame hΓ hw hwR).mono
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,⟨(neg_le_neg hQtube).trans_lt ht.1,ht.2.trans_le hQtube⟩⟩
  · intro z hz v _
    have hb : Q*‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw)) z‖≤1 :=
      (mul_le_mul_of_nonneg_right hQtube (norm_nonneg _)).trans
        (F.regularCompatibleLower_curvature_bound i htame hΓ hw hwR hz)
    calc
      _ ≤ Q*(‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw)) z‖*‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hQ.le
      _ = (Q*‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw)) z‖)*‖v‖ := by ring
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  · exact ((F.regularCompatibleHoles_roundifiable i htame hΓ hw hwR c).2)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_roundRelativePaths] do
    unless (←getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
