import ExtendibilityPaper.Geometry.SmoothDiskCompatibleRoundification
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter

/-! # Both original corrected holes rounded about any common center

The width threshold is chosen before the common target center. The actual
compact translation changes the endpoint center without changing either
original hole, and retains the support-before-final-size order.
-/
noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

include htame hΓ in
theorem exists_regularCompatibleHoles_roundifiable_at_center :
    ∃ w₀ : ℝ, 0<w₀ ∧ w₀≤R/8 ∧ ∀ (w : ℝ) (hw : 0<w), w≤w₀ →
      ∀ c : Ambient d,
        SmoothRoundIsotopy.Roundifiable (F.regularCompatibleUpperHole i w hw)
          {z | F.regularCompatibleUpperFunction i w hw z<w} c ∧
        SmoothRoundIsotopy.Roundifiable (F.regularCompatibleLowerHole i w hw)
          {z | F.regularCompatibleLowerFunction i w hw z<w} c := by
  obtain ⟨w₀,hw₀,hw₀R,hround⟩ := F.exists_regularCompatibleHoles_roundifiable i htame hΓ
  exact ⟨w₀,hw₀,hw₀R,fun w hw hww c =>
    ⟨(hround w hw hww).1.change_center c,(hround w hw hww).2.change_center c⟩⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHoles_roundifiable_at_center
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
