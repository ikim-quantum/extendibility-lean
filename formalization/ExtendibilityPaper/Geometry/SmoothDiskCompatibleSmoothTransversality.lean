import ExtendibilityPaper.Geometry.SmoothDiskCompatibleNormalGraph
import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal

/-! # Smooth reference normals transverse to the actual compatible levels

The normal here is the actual normalized gradient of the uncorrected smooth
patch distance. The corrected derivative is positive in this direction on
its entire actual level, and on a derived closed neighborhood of that level.
No normal graph, smooth equivalence, or isotopy is assumed or concluded.
-/
noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

private theorem derivative_normal_ge_three_sixteenths
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (z : E)
    (hg : (1/2 : ℝ) ≤ ‖fderiv ℝ g z‖)
    (hfg : ‖fderiv ℝ f z - fderiv ℝ g z‖ ≤ (5/16 : ℝ)) :
    (3/16 : ℝ) ≤ fderiv ℝ f z (SmoothLevel.normal g z) := by
  have hgpos : 0 < ‖fderiv ℝ g z‖ := by linarith
  have hn := SmoothLevel.norm_normal g hgpos
  have he := (fderiv ℝ f z - fderiv ℝ g z).le_opNorm (SmoothLevel.normal g z)
  rw [hn, mul_one] at he
  have he' : |fderiv ℝ f z (SmoothLevel.normal g z) -
      fderiv ℝ g z (SmoothLevel.normal g z)| ≤ (5/16 : ℝ) := he.trans hfg
  have hs := SmoothLevelFamily.spatialDerivative_normal
    (fun p : ℝ × E => g p.2) (0, z) hgpos
  change fderiv ℝ g z (SmoothLevel.normal g z) = ‖fderiv ℝ g z‖ at hs
  rw [hs] at he'
  linarith [(abs_le.mp he').1]

private theorem exists_cthickening_transverse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K : Set E} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, 0 < ‖fderiv ℝ g z‖)
    (htrans : ∀ z ∈ K, (3/16 : ℝ) ≤ fderiv ℝ f z (SmoothLevel.normal g z)) :
    ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ ∞ (SmoothLevel.normal g) (cthickening δ K) ∧
      ∀ z ∈ cthickening δ K,
        (1/8 : ℝ) < fderiv ℝ f z (SmoothLevel.normal g z) := by
  let O : Set E := {z | 0 < ‖fderiv ℝ g z‖}
  have hO : IsOpen O :=
    isOpen_lt continuous_const (hg.continuous_fderiv (by simp)).norm
  have hn : ContDiffOn ℝ ∞ (SmoothLevel.normal g) O :=
    SmoothLevel.contDiffOn_normal hg (fun _ hz => hz)
  have ht : ContinuousOn (fun z => fderiv ℝ f z (SmoothLevel.normal g z)) O :=
    (hf.continuous_fderiv (by simp)).continuousOn.clm_apply hn.continuousOn
  let U := O ∩ (fun z => fderiv ℝ f z (SmoothLevel.normal g z)) ⁻¹' Ioi (1/8)
  have hU : IsOpen U := ht.isOpen_inter_preimage hO isOpen_Ioi
  have hKU : K ⊆ U := by
    intro z hz
    exact ⟨hreg z hz, lt_of_lt_of_le (by norm_num) (htrans z hz)⟩
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ, hn.mono (hδU.trans inter_subset_left), fun z hz => (hδU hz).2⟩

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0 < w) (hwR : w ≤ R/8)

include htame hΓ hwR in
/-- The uncorrected smooth patch normal is quantitatively transverse to
the whole corrected upper level. -/
theorem regularCompatibleUpper_smoothNormal_transverse {z : Ambient d}
    (hz : F.regularCompatibleUpperFunction i w hw z = w) :
    (3/16 : ℝ) ≤ fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z
      (SmoothLevel.normal (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0 < ρ := CompatibleSmoothingScale.radius_pos hw
  have hb := F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ z
  change infDist z (F.upperPatch i)-11*ρ ≤ F.regularCompatibleUpperFunction i w hw z ∧
    F.regularCompatibleUpperFunction i w hw z ≤ infDist z (F.upperPatch i)+11*ρ at hb
  rw [hz] at hb
  have hρw : ρ ≤ w/64 := (CompatibleSmoothingScale.budgets hw).1
  have hband : z ∈ distanceLevelBand (F.upperPatch i) w := by
    constructor <;> linarith [hb.1, hb.2]
  exact derivative_normal_ge_three_sixteenths _ _ z
    (half_le_norm_fderiv_smoothDistance_on_band (F.isCompact_upperPatch i) R
      (F.upperPatch_hasReach i htame hΓ) hw hwR ρ hρ hρw hband)
    (F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

include htame hΓ hwR in
/-- The uncorrected smooth patch normal is quantitatively transverse to
the whole corrected lower level. -/
theorem regularCompatibleLower_smoothNormal_transverse {z : Ambient d}
    (hz : F.regularCompatibleLowerFunction i w hw z = w) :
    (3/16 : ℝ) ≤ fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z
      (SmoothLevel.normal (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0 < ρ := CompatibleSmoothingScale.radius_pos hw
  have hb := F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ z
  change infDist z (F.lowerPatch i)-11*ρ ≤ F.regularCompatibleLowerFunction i w hw z ∧
    F.regularCompatibleLowerFunction i w hw z ≤ infDist z (F.lowerPatch i)+11*ρ at hb
  rw [hz] at hb
  have hρw : ρ ≤ w/64 := (CompatibleSmoothingScale.budgets hw).1
  have hband : z ∈ distanceLevelBand (F.lowerPatch i) w := by
    constructor <;> linarith [hb.1, hb.2]
  exact derivative_normal_ge_three_sixteenths _ _ z
    (half_le_norm_fderiv_smoothDistance_on_band (F.isCompact_lowerPatch i) R
      (F.lowerPatch_hasReach i htame hΓ) hw hwR ρ hρ hρw hband)
    (F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

include htame hΓ hwR in
/-- A positive closed neighborhood of the entire compact corrected upper
level has a genuinely smooth reference normal and strictly positive crossing derivative. -/
theorem exists_regularCompatibleUpper_smoothTransverse_neighborhood :
    ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (SmoothLevel.normal
        (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
          (CompatibleSmoothingScale.radius_pos hw)))
        (cthickening δ {z | F.regularCompatibleUpperFunction i w hw z = w}) ∧
      ∀ z ∈ cthickening δ {z | F.regularCompatibleUpperFunction i w hw z = w},
        (1/8 : ℝ) < fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z
          (SmoothLevel.normal (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
            (CompatibleSmoothingScale.radius_pos hw)) z) := by
  apply exists_cthickening_transverse (F.contDiff_regularCompatibleUpperFunction i w hw)
    (contDiff_smoothDistance _ _ _)
    ((F.isCompact_regularCompatibleUpperHole i hw).of_isClosed_subset
      (isClosed_eq (F.contDiff_regularCompatibleUpperFunction i w hw).continuous continuous_const)
      (fun _ hz => hz.le))
  · intro z hz
    have ht := F.regularCompatibleUpper_smoothNormal_transverse i htame hΓ hw hwR hz
    by_contra hn
    have hzD : fderiv ℝ (smoothDistance (F.upperPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hn) (norm_nonneg _))
    simp [SmoothLevel.normal, SmoothLevel.scalarGradient, hzD] at ht
    norm_num at ht
  · exact fun z hz => F.regularCompatibleUpper_smoothNormal_transverse i htame hΓ hw hwR hz

include htame hΓ hwR in
/-- The lower corrected level has the same derived smooth transverse neighborhood. -/
theorem exists_regularCompatibleLower_smoothTransverse_neighborhood :
    ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (SmoothLevel.normal
        (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
          (CompatibleSmoothingScale.radius_pos hw)))
        (cthickening δ {z | F.regularCompatibleLowerFunction i w hw z = w}) ∧
      ∀ z ∈ cthickening δ {z | F.regularCompatibleLowerFunction i w hw z = w},
        (1/8 : ℝ) < fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z
          (SmoothLevel.normal (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
            (CompatibleSmoothingScale.radius_pos hw)) z) := by
  apply exists_cthickening_transverse (F.contDiff_regularCompatibleLowerFunction i w hw)
    (contDiff_smoothDistance _ _ _)
    ((F.isCompact_regularCompatibleLowerHole i hw).of_isClosed_subset
      (isClosed_eq (F.contDiff_regularCompatibleLowerFunction i w hw).continuous continuous_const)
      (fun _ hz => hz.le))
  · intro z hz
    have ht := F.regularCompatibleLower_smoothNormal_transverse i htame hΓ hw hwR hz
    by_contra hn
    have hzD : fderiv ℝ (smoothDistance (F.lowerPatch i) (CompatibleSmoothingScale.radius w)
        (CompatibleSmoothingScale.radius_pos hw)) z = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hn) (norm_nonneg _))
    simp [SmoothLevel.normal, SmoothLevel.scalarGradient, hzD] at ht
    norm_num at ht
  · exact fun z hz => F.regularCompatibleLower_smoothNormal_transverse i htame hΓ hw hwR hz

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_smoothNormal_transverse,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_smoothNormal_transverse,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUpper_smoothTransverse_neighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleLower_smoothTransverse_neighborhood] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
