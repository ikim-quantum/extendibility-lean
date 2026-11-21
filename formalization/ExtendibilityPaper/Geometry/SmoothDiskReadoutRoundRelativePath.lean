import ExtendibilityPaper.Geometry.SmoothDiskReadoutRoundification
import ExtendibilityPaper.Geometry.SmoothDiskReadoutTameness
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTameness
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath

/-! The literal readouts have actual round-terminal relative paths at the
same dimension-dependent tame radius as the doubled host. The original
smoothing kernel, source and fixed full closed outer collar are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d]

private theorem patchReadout_roundRelativePaths
    {S : Set (Ambient d)} (hS : IsCompact S) {R a Q : ℝ}
    (hreach : HasReach S R) (ha : 0<a) (haR : a≤R/4)
    (hQ : 0<Q) (hQa : Q≤a/512) (c : Ambient d)
    (hround : SmoothRoundIsotopy.Roundifiable
      {z | patchReadoutFunction S a ha z≤2*a/4}
      {z | patchReadoutFunction S a ha z<2*a/4} c) :
    SmoothRoundIsotopy.HasPrescribedRelativePaths (patchReadoutFunction S a ha)
      (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity))
      (2*a/4) Q c
      (fun z hz => QuarterNeighborhood.boundary_regular hS R hreach
        (by positivity : 0<2*a) (by linarith) ⟨z,hz⟩) := by
  apply SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer _ _ _ hQ
  · apply (patchReadout_normalTube_injOn hS hreach ha haR).mono
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,⟨(neg_le_neg hQa).trans_lt ht.1,ht.2.trans_le hQa⟩⟩
  · intro z hz v _
    have hb : Q*‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖≤1 :=
      (mul_le_mul_of_nonneg_right hQa (norm_nonneg _)).trans
        (patchReadout_normal_fderiv_bound hS hreach ha haR z hz)
    calc
      _ ≤ Q*(‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖*‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hQ.le
      _ = (Q*‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖)*‖v‖ := by ring
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  · exact hround

variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (c : Ambient d)

include htame hΓ haR in
theorem smoothedUpperReadout_roundRelativePaths :
    SmoothRoundIsotopy.HasPrescribedRelativePaths
      (patchReadoutFunction (F.upperPatch i) a ha)
      (QuarterNeighborhood.contDiff_definingFunction (F.upperPatch i) (2*a) (by positivity))
      (2*a/4) (regularCompatibleTameRadius d a) c
      (fun z hz => QuarterNeighborhood.boundary_regular (F.isCompact_upperPatch i) R
        (F.upperPatch_hasReach i htame hΓ) (by positivity : 0<2*a) (by linarith) ⟨z,hz⟩) := by
  have hQa : regularCompatibleTameRadius d a≤a/512 := by
    have := regularCompatibleTameRadius_le_scale d a
    linarith
  exact patchReadout_roundRelativePaths (F.isCompact_upperPatch i)
    (F.upperPatch_hasReach i htame hΓ) ha haR (regularCompatibleTameRadius_pos d ha) hQa c
    (F.patchReadoutHoles_roundifiable i htame hΓ ha haR c).1

include htame hΓ haR in
theorem smoothedLowerReadout_roundRelativePaths :
    SmoothRoundIsotopy.HasPrescribedRelativePaths
      (patchReadoutFunction (F.lowerPatch i) a ha)
      (QuarterNeighborhood.contDiff_definingFunction (F.lowerPatch i) (2*a) (by positivity))
      (2*a/4) (regularCompatibleTameRadius d a) c
      (fun z hz => QuarterNeighborhood.boundary_regular (F.isCompact_lowerPatch i) R
        (F.lowerPatch_hasReach i htame hΓ) (by positivity : 0<2*a) (by linarith) ⟨z,hz⟩) := by
  have hQa : regularCompatibleTameRadius d a≤a/512 := by
    have := regularCompatibleTameRadius_le_scale d a
    linarith
  exact patchReadout_roundRelativePaths (F.isCompact_lowerPatch i)
    (F.lowerPatch_hasReach i htame hΓ) ha haR (regularCompatibleTameRadius_pos d ha) hQa c
    (F.patchReadoutHoles_roundifiable i htame hΓ ha haR c).2

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadout_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadout_roundRelativePaths] do
    unless (←getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
