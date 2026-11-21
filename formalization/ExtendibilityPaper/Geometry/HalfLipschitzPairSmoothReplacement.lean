import ExtendibilityPaper.Geometry.HalfLipschitzPairNormalizedConfiguration
import ExtendibilityPaper.Geometry.HalfLipschitzPairThickness
import ExtendibilityPaper.Geometry.NormalizedReplacementComparison
import ExtendibilityPaper.Geometry.SmoothDiskSimilarityTopology
import ExtendibilityPaper.Geometry.RawRecipeSmoothScaleReduction

/-! # Smooth replacement for arbitrary near-flat hemisphere pairs

The frame, graph order and physical region comparisons are derived from the
two actual sheet maps. No global chart or affine interpolation is assumed.
One disk works for every later replacement thickness and dominates the
original intrinsic enclosed-interior configuration.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
open SmoothedRoundedLens NormalizedSmoothReplacement
variable {d : ℕ} {R : ℝ} (p : HalfLipschitzPair d R)

theorem exists_smoothReplacement {a : ℝ} (ha : 0<a) (haScale : a≤p.scale) :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*smoothedReplacementConstant d*a) ∧
      ∀b, 0<b → b≤smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) (p.configuration a) ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨J,_hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  let f := p.coordinateSheet (maxFrameOfIsometry J) p.lower
  let g := p.coordinateSheet (maxFrameOfIsometry J) p.upper
  have ht : 0<a/p.scale := div_pos ha p.scale_pos
  have ht1 : a/p.scale≤1 := (div_le_one p.scale_pos).mpr haScale
  let F₀ := replacementDiskEmbedding d (a/p.scale) ht ht1 f g hf hg hfg horder
  let L := coordinateRotation J
  let F := F₀.similarity 0 p.scale p.scale_pos L
  have htame₀ := replacementDiskEmbedding_isTameBoundary d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hreach₀ := replacementDiskEmbedding_equator_hasReach d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hscale : p.scale*(2*smoothedReplacementConstant d*(a/p.scale))=
      2*smoothedReplacementConstant d*a := by field_simp [p.scale_pos.ne']
  refine ⟨F,?_,?_,?_⟩
  · have h := SmoothDiskEmbedding.IsTameBoundary.similarity F₀ 0 p.scale p.scale_pos L htame₀
    rw [hscale] at h
    exact h
  · have h := F₀.similarity_equator_hasReach 0 p.scale p.scale_pos L (Fin.last d) hreach₀
    rw [hscale] at h
    exact h
  · intro b hb hba
    have hb' : 0<b/p.scale := div_pos hb p.scale_pos
    have hba' : b/p.scale≤smoothedReplacementConstant d*(a/p.scale) := by
      calc
        b/p.scale ≤ (smoothedReplacementConstant d*a)/p.scale :=
          div_le_div_of_nonneg_right hba p.scale_pos.le
        _ = _ := by ring
    have hstrong := NormalizedSmoothReplacement.configuration_stronger
      d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    obtain ⟨hcore,hsupport⟩ := configuration_ball_topology d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    have hbscale : p.scale*(b/p.scale)=b := mul_div_cancel₀ b p.scale_pos.ne'
    refine ⟨?_,?_,?_⟩
    · constructor
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.input_subset
        rw [p.coordinateConfiguration_input a J hf hg] at h
        have he := F₀.similarity_configuration_input 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.discarded_subset
        rw [p.coordinateConfiguration_discardedSide a J hf hg] at h
        have he := F₀.similarity_configuration_discardedSide 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.interior_subset
        rw [p.coordinateConfiguration_C a J hf hg horder] at h
        have he := F₀.similarity_configuration_C 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.support_subset
        rw [p.coordinateConfiguration_support a J hf hg horder] at h
        have he := F₀.similarity_configuration_support 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
    · obtain ⟨eC⟩ := hcore
      refine ⟨(eC.trans
        (F₀.similarity_coreHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).C = _
      rw [hbscale]
    · obtain ⟨eS⟩ := hsupport
      refine ⟨(eS.trans
        (F₀.similarity_supportHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).support = _
      rw [hbscale]

theorem cappedReplacement_budget {a : ℝ} (ha : 0≤a) (haR : a≤R/2) :
    rawRecipeReplacementConstant d*a≤smoothedReplacementConstant d*p.cappedThickness a := by
  have h := mul_le_mul_of_nonneg_left (p.third_le_cappedThickness ha haR)
    (smoothedReplacementConstant_pos d).le
  dsimp [rawRecipeReplacementConstant]
  nlinarith

/-- Capping loses at most a factor of three on the whole `a ≤ R/2` window,
and exact monotonicity restores the original target thickness. -/
theorem exists_smoothReplacement_all_thicknesses {a : ℝ} (ha : 0<a) (haR : a≤R/2) :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*rawRecipeReplacementConstant d*a) ∧
      ∀b, 0<b → b≤rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) (p.configuration a) ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨F,htame,hreach,hconfig⟩ :=
    p.exists_smoothReplacement (p.cappedThickness_pos ha) (p.cappedThickness_le_scale a)
  have hsmall : 0<2*rawRecipeReplacementConstant d*a := by
    have hc := rawRecipeReplacementConstant_pos d
    positivity
  have hradius : 2*rawRecipeReplacementConstant d*a≤
      2*smoothedReplacementConstant d*p.cappedThickness a := by
    linarith [p.cappedReplacement_budget ha.le haR]
  refine ⟨F,htame.mono hsmall hradius,hreach.mono hradius,?_⟩
  intro b hb hba
  obtain ⟨hs,hC,hS⟩ := hconfig b hb (hba.trans (p.cappedReplacement_budget ha.le haR))
  exact ⟨hs.trans (p.configuration_stronger (p.cappedThickness_le_original a)),hC,hS⟩

/-- The dimension-only scale threshold constructs the actual stronger disk
with exactly the thickness and reach scales required by native recovery. -/
theorem exists_smooth_scale_reduction {a r A S : ℝ}
    (hA : 0<A) (hS : 0<S) (hr : 0<r) (haR : a≤R/2)
    (hlarge : rawRecipeSmoothThreshold d A S*r≤a) :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (S*(A*r)) ∧ HasReach (F.equator (Fin.last d)) (S*(A*r)) ∧
      Configuration.Stronger (F.configuration (Fin.last d) (A*r)) (p.configuration a) := by
  have ha : 0<a := (mul_pos (rawRecipeSmoothThreshold_pos d hA) hr).trans_le hlarge
  have hc := rawRecipeReplacementConstant_pos d
  have hscale : max 1 S*(A*r)≤rawRecipeReplacementConstant d*a := by
    have hh := mul_le_mul_of_nonneg_left hlarge hc.le
    dsimp [rawRecipeSmoothThreshold] at hh
    have he : rawRecipeReplacementConstant d*((max 1 S*A/rawRecipeReplacementConstant d)*r)=
        max 1 S*(A*r) := by field_simp
    rw [he] at hh
    exact hh
  have hb : 0<A*r := mul_pos hA hr
  have hba : A*r≤rawRecipeReplacementConstant d*a := by
    have hh : A*r≤max 1 S*(A*r) := by
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) S) hb.le
    exact hh.trans hscale
  have hSa : S*(A*r)≤2*rawRecipeReplacementConstant d*a := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) S) hb.le).trans hscale
    nlinarith [mul_pos hc ha]
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses ha haR
  obtain ⟨hstrong,_hcore,_hsupport⟩ := hrecipe (A*r) hb hba
  exact ⟨F,htame.mono (mul_pos hS hb) hSa,hreach.mono hSa,hstrong⟩

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_smoothReplacement,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.cappedReplacement_budget,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_smoothReplacement_all_thicknesses,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_smooth_scale_reduction] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
