import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessReach

/-! # Isotropic holes for the completed arms of Theorem 9.13

The uniform completed arms are rebuilt with holes whose fillets have normal
extent `a/16`. Each hole is the rounded normal tube over the same controlled
cap of the replacement disk, with model height `16*η` and normal scale
`a/(16*η)`. Its faces are at height `±a` and its wall is straight up to
height `15a/16`. The configuration, its strength, the separation `a/20` of
the attaching regions and both arm identities are those of the uniform
recipe. A tame radius of the holes is not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness

/-- The completed arms of the standard configurations with isotropic holes.
The statement of the uniform recipe holds, and the two holes are the rounded
normal tubes of model height `16*η` over the controlled caps about the two
poles. -/
theorem exists_isotropic_completed_arm_disks {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
      OccupiedCut J j q (a/5) ∧ CompletedArms F j a (a/20) J q Gu Gl ∧
      ∃ (normal : F.toImmersedRegion.UnitNormal) (ρu ηu ρl ηl : ℝ),
        0 < ηu ∧ 0 < ηl ∧ 0 < ρu ∧ 0 < ρl ∧
        Gu.image = roundedTube F normal (EuclideanSpace.single j (1:ℝ)) (norm_pole j)
          ηu (16*ηu) ρu (a/(16*ηu)) ∧
        Gl.image = roundedTube F normal (-EuclideanSpace.single j (1:ℝ)) (norm_neg_pole j)
          ηl (16*ηl) ρl (a/(16*ηl)) := by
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
  obtain ⟨_,⟨ρ₁,η₁,Ku⟩,⟨ρ₂,η₂,Kl⟩⟩ := hrecipe (m*r) ha (by linarith)
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  have h1 := Ku.eta_pos
  have h2 := Kl.eta_pos
  have e1 : m*r/(16*η₁)*(16*η₁) = m*r := by field_simp
  have e2 : m*r/(16*η₂)*(16*η₂) = m*r := by field_simp
  obtain ⟨Gu,hGu⟩ := exists_roundedTube_disk F normal
    (EuclideanSpace.single (Fin.last n) (1:ℝ)) (norm_pole (Fin.last n)) hcurv hTube
    Ku.eta_pos Ku.eta_small (by linarith : 4*η₁ ≤ 16*η₁) Ku.radius_pos
    (by positivity : 0 < m*r/(16*η₁)) (by rw [e1]; linarith)
  obtain ⟨Gl,hGl⟩ := exists_roundedTube_disk F normal
    (-EuclideanSpace.single (Fin.last n) (1:ℝ)) (norm_neg_pole (Fin.last n)) hcurv hTube
    Kl.eta_pos Kl.eta_small (by linarith : 4*η₂ ≤ 16*η₂) Kl.radius_pos
    (by positivity : 0 < m*r/(16*η₂)) (by rw [e2]; linarith)
  have Su : HoleSandwich F normal (EuclideanSpace.single (Fin.last n) (1:ℝ))
      (norm_pole (Fin.last n)) (m*r) ρ₁ η₁ Gu.image := by
    rw [hGu]
    exact roundedTube_sandwich F normal _ _ Ku.eta_pos (by linarith) Ku.radius_pos
      (by positivity) e1
  have Sl : HoleSandwich F normal (-EuclideanSpace.single (Fin.last n) (1:ℝ))
      (norm_neg_pole (Fin.last n)) (m*r) ρ₂ η₂ Gl.image := by
    rw [hGl]
    exact roundedTube_sandwich F normal _ _ Kl.eta_pos (by linarith) Kl.radius_pos
      (by positivity) e2
  obtain ⟨q,H⟩ := completedArms_of_sandwich F normal (Fin.last n) hTube hcurv hR ha le_rfl
    (by positivity : 0 < m*r/20) Ku Kl Gu Gl Su Sl
  have hocc := H.occupied
  rw [show 4*(m*r/20) = m*r/5 by ring] at hocc
  exact ⟨F,_,Gu,Gl,q,⟨hR,normal,hcurv,hTube⟩,hreach',H.stronger.trans hstrong,
    H.occupied.image,hocc,H,normal,ρ₁,η₁,ρ₂,η₂,h1,h2,Ku.radius_pos,Kl.radius_pos,hGu,hGl⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.exists_isotropic_completed_arm_disks] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_isotropic_completed_arm_disks
