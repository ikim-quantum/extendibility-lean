import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric
import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessRecipe

/-! # Completed arms of Theorem 9.13 for holes with a metric wall

For the smooth replacement of a standard configuration at thickness `a`,
any two smooth disks that are admissible holes about the two poles give
both completed arms, with the core disk `J` and the strength ordering of
the uniform recipe. The separation `δ` is any positive number with
`a + δ` at most the inner wall radii. In particular the zero sublevels of
the smooth maximum of width `a^2/8` of the wall function of radius `3a/2`
and of a slab function are admissible with separation `a/4`, whenever they
are images of smooth disks. That these sublevels are images of smooth
disks is not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness ReverseArmHeightWall

/-- The completed arms of the standard configurations for every pair of
admissible holes. The replacement disk `F` and the core disk `J` do not
depend on the holes. -/
theorem exists_metric_completed_arm_frame {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J : SmoothDiskEmbedding (n+1)),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      ∀ (Gu Gl : SmoothDiskEmbedding (n+1)) (δ c₁ c₂ c₃ c₄ : ℝ), 0 < δ →
        a + δ ≤ c₁ → c₂ < 2*a → a + δ ≤ c₃ → c₄ < 2*a →
        MetricSandwich F (EuclideanSpace.single j (1:ℝ)) a c₁ c₂ Gu.image →
        MetricSandwich F (-EuclideanSpace.single j (1:ℝ)) a c₃ c₄ Gl.image →
        ∃ q : Configuration (Ambient (n+1)),
          Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
          OccupiedCut J j q (4*δ) ∧ CompletedArms F j a δ J q Gu Gl := by
  dsimp only
  have ha := mul_pos hm hr
  have hc := rawRecipeReplacementConstant_pos n
  have hscale : 8*(m*r) ≤ rawRecipeReplacementConstant n*b := by
    have hh := mul_le_mul_of_nonneg_left hlarge hc.le
    dsimp [rawRecipeSmoothThreshold] at hh
    rw [max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hh
    have he : rawRecipeReplacementConstant n*(4*(2*m)/rawRecipeReplacementConstant n*r) =
        8*(m*r) := by field_simp; ring
    rw [he] at hh
    exact hh
  have hSa : 8*(m*r) ≤ 2*rawRecipeReplacementConstant n*b := by
    nlinarith [mul_pos hc p.thickness_pos]
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses_capControl
  have hT : F.IsTameBoundary (8*(m*r)) := htame.mono (by positivity) hSa
  have hreach' : HasReach (F.equator (Fin.last n)) (8*(m*r)) :=
    fun x hx => hreach x (thickening_mono hSa _ hx)
  obtain ⟨hstrong,_,_⟩ := hrecipe (2*(m*r)) (by positivity) (by linarith)
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  refine ⟨F,F.smoothInnerDisk normal hR hTube ha (by linarith) hcurv,⟨hR,normal,hcurv,hTube⟩,
    hreach',?_⟩
  intro Gu Gl δ c₁ c₂ c₃ c₄ hδ h1 h2 h3 h4 Su Sl
  obtain ⟨q,H⟩ := completedArms_of_metricSandwich F normal (Fin.last n) hTube hcurv hR ha le_rfl
    hδ h1 h2 h3 h4 Gu Gl Su Sl
  exact ⟨q,H.stronger.trans hstrong,H.occupied.image,H.occupied,H⟩

/-- The rounded metric holes. If the zero sublevels of the smooth maximum
of width `a^2/8` of the wall functions of radius `3a/2` about the two
patches and of a slab function are images of smooth disks, these disks give
both completed arms with separation `a/4`. -/
theorem exists_rounded_metric_completed_arms {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J : SmoothDiskEmbedding (n+1)),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      ∀ (Gu Gl : SmoothDiskEmbedding (n+1)) (V : Ambient (n+1) → ℝ),
        {x | V x ≤ 0} = cthickening a (range F.boundaryMap) →
        Gu.image = {x | roundedMax (a^2/8) (patchWall (F.upperPatch j) (3/2*a)) V x ≤ 0} →
        Gl.image = {x | roundedMax (a^2/8) (patchWall (F.lowerPatch j) (3/2*a)) V x ≤ 0} →
        ∃ q : Configuration (Ambient (n+1)),
          Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
          OccupiedCut J j q a ∧ CompletedArms F j a (a/4) J q Gu Gl := by
  dsimp only
  have ha := mul_pos hm hr
  obtain ⟨F,J,hT,hreach,H⟩ := exists_metric_completed_arm_frame hm hr p hlarge
  refine ⟨F,J,hT,hreach,?_⟩
  intro Gu Gl V hV hGu hGl
  have hη : 0 < (m*r)^2/8 := by positivity
  have hc0 : (0:ℝ) ≤ 3/2*(m*r) := by positivity
  have hηc : 3/2*((m*r)^2/8) ≤ (3/2*(m*r))^2 := by nlinarith [sq_nonneg (m*r)]
  have hinner : m*r + m*r/4 ≤ Real.sqrt ((3/2*(m*r))^2 - 3/2*((m*r)^2/8)) := by
    rw [Real.le_sqrt' (by positivity)]
    nlinarith [sq_nonneg (m*r)]
  have houter : 3/2*(m*r) < 2*(m*r) := by linarith
  have Su := roundedMax_sandwich F (EuclideanSpace.single (Fin.last n) (1:ℝ)) hη hc0 hηc hV
  have Sl := roundedMax_sandwich F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) hη hc0 hηc hV
  rw [nearPatch_pole, ← hGu] at Su
  rw [nearPatch_neg_pole, ← hGl] at Sl
  obtain ⟨q,h1,h2,h3,h4⟩ := H Gu Gl (m*r/4) _ _ _ _ (by positivity) hinner houter hinner houter
    Su Sl
  rw [show 4*(m*r/4) = m*r by ring] at h3
  exact ⟨q,h1,h2,h3,h4⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.exists_metric_completed_arm_frame,
      ``ExtendibilityPaper.SectionNine.exists_rounded_metric_completed_arms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_metric_completed_arm_frame
#print axioms ExtendibilityPaper.SectionNine.exists_rounded_metric_completed_arms
