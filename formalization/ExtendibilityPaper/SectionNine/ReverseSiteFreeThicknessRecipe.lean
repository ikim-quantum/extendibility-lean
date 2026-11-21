import ExtendibilityPaper.SectionNine.ReverseArmHeightWallRecipe
import ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness

/-! # Completed arms of Theorem 9.13 at a site-free thickness

The smooth replacement of a standard configuration is one disk `F` for the
whole window of thicknesses of the recipe. With the threshold
`rawRecipeSmoothThreshold n (4*m) 4*r ≤ b` this window contains every
thickness up to `2*m*r`, and `F` is tame with radius `16*m*r`. At every
thickness `a` of the window the constructions of the uniform recipe, of the
isotropic holes and of the holes with a metric wall apply to the same `F`.
They are collected in `ArmFrameAt`: the core disk `J`, the strength
ordering against the original configuration, the separation `a/20`, and the
tame radius `8*a`.

For a spin system the thickness is then selected in the open window between
`m*r` and `2*m*r` such that no site lies on the frontier of the support.
The disk `F` does not depend on the spin system. The selection uses neither
a tame radius of the holes nor a recognition of the doubled source, and no
state enters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness ReverseArmHeightWall
universe u

/-- The completed arms over the disk `F` at thickness `a`, relative to a
reference configuration `p₀` and with core disk `J`. The first field is
the pair of holes of the uniform recipe, the second the pair of isotropic
holes, and the third admits every pair of smooth disks that are admissible
holes with a metric wall. -/
structure ArmFrameAt {n : ℕ} (F J : SmoothDiskEmbedding (n+1))
    (p₀ : Configuration (Ambient (n+1))) (a : ℝ) : Prop where
  tame : F.IsTameBoundary (8*a)
  reach : HasReach (F.equator (Fin.last n)) (8*a)
  standard : ∃ (Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
    Configuration.Stronger q p₀ ∧ J.image = q.C ∧
    OccupiedCut J (Fin.last n) q (a/5) ∧ CompletedArms F (Fin.last n) a (a/20) J q Gu Gl ∧
    ∃ (normal : F.toImmersedRegion.UnitNormal) (ρu ηu ρl ηl : ℝ),
      Gu.image = hole F normal (EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_pole (Fin.last n)) a ρu ηu ∧
      Gl.image = hole F normal (-EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_neg_pole (Fin.last n)) a ρl ηl
  isotropic : ∃ (Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
    Configuration.Stronger q p₀ ∧ J.image = q.C ∧
    OccupiedCut J (Fin.last n) q (a/5) ∧ CompletedArms F (Fin.last n) a (a/20) J q Gu Gl ∧
    ∃ (normal : F.toImmersedRegion.UnitNormal) (ρu ηu ρl ηl : ℝ),
      0 < ηu ∧ 0 < ηl ∧ 0 < ρu ∧ 0 < ρl ∧
      Gu.image = roundedTube F normal (EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_pole (Fin.last n)) ηu (16*ηu) ρu (a/(16*ηu)) ∧
      Gl.image = roundedTube F normal (-EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_neg_pole (Fin.last n)) ηl (16*ηl) ρl (a/(16*ηl))
  metric : ∀ (Gu Gl : SmoothDiskEmbedding (n+1)) (δ c₁ c₂ c₃ c₄ : ℝ), 0 < δ →
    a + δ ≤ c₁ → c₂ < 2*a → a + δ ≤ c₃ → c₄ < 2*a →
    MetricSandwich F (EuclideanSpace.single (Fin.last n) (1:ℝ)) a c₁ c₂ Gu.image →
    MetricSandwich F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) a c₃ c₄ Gl.image →
    ∃ q : Configuration (Ambient (n+1)),
      Configuration.Stronger q p₀ ∧ J.image = q.C ∧
      OccupiedCut J (Fin.last n) q (4*δ) ∧ CompletedArms F (Fin.last n) a δ J q Gu Gl

namespace ArmFrameAt
variable {n : ℕ} {F J : SmoothDiskEmbedding (n+1)} {p₀ : Configuration (Ambient (n+1))} {a : ℝ}

/-- The pair of holes of the uniform recipe, without their description. -/
theorem uniform (A : ArmFrameAt F J p₀ a) :
    ∃ (Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      Configuration.Stronger q p₀ ∧ J.image = q.C ∧
      OccupiedCut J (Fin.last n) q (a/5) ∧ CompletedArms F (Fin.last n) a (a/20) J q Gu Gl := by
  obtain ⟨Gu,Gl,q,h1,h2,h3,h4,_⟩ := A.standard
  exact ⟨Gu,Gl,q,h1,h2,h3,h4⟩

/-- The rounded metric holes. If the zero sublevels of the smooth maximum
of width `a^2/8` of the wall functions of radius `3a/2` about the two
patches and of a slab function are images of smooth disks, these disks give
both completed arms with separation `a/4`. -/
theorem rounded_metric (A : ArmFrameAt F J p₀ a) (ha : 0 < a)
    (Gu Gl : SmoothDiskEmbedding (n+1)) (V : Ambient (n+1) → ℝ)
    (hV : {x | V x ≤ 0} = cthickening a (range F.boundaryMap))
    (hGu : Gu.image =
      {x | roundedMax (a^2/8) (patchWall (F.upperPatch (Fin.last n)) (3/2*a)) V x ≤ 0})
    (hGl : Gl.image =
      {x | roundedMax (a^2/8) (patchWall (F.lowerPatch (Fin.last n)) (3/2*a)) V x ≤ 0}) :
    ∃ q : Configuration (Ambient (n+1)),
      Configuration.Stronger q p₀ ∧ J.image = q.C ∧
      OccupiedCut J (Fin.last n) q a ∧ CompletedArms F (Fin.last n) a (a/4) J q Gu Gl := by
  have hη : 0 < a^2/8 := by positivity
  have hc0 : (0:ℝ) ≤ 3/2*a := by positivity
  have hηc : 3/2*(a^2/8) ≤ (3/2*a)^2 := by nlinarith [sq_nonneg a]
  have hinner : a + a/4 ≤ Real.sqrt ((3/2*a)^2 - 3/2*(a^2/8)) := by
    rw [Real.le_sqrt' (by positivity)]
    nlinarith [sq_nonneg a]
  have houter : 3/2*a < 2*a := by linarith
  have Su := roundedMax_sandwich F (EuclideanSpace.single (Fin.last n) (1:ℝ)) hη hc0 hηc hV
  have Sl := roundedMax_sandwich F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) hη hc0 hηc hV
  rw [nearPatch_pole, ← hGu] at Su
  rw [nearPatch_neg_pole, ← hGl] at Sl
  obtain ⟨q,h1,h2,h3,h4⟩ := A.metric Gu Gl (a/4) _ _ _ _ (by positivity) hinner houter hinner
    houter Su Sl
  rw [show 4*(a/4) = a by ring] at h3
  exact ⟨q,h1,h2,h3,h4⟩

end ArmFrameAt

/-- Completed arms have the support of the configuration of the disk, so a
thickness with no site on the frontier of that support has no site on the
frontier of the support of the arm configuration. -/
theorem completedArms_site_free {d : ℕ} [NeZero d] {F J Gu Gl : SmoothDiskEmbedding d}
    {i : Fin d} {a δ : ℝ} {q : Configuration (Ambient d)}
    (CA : CompletedArms F i a δ J q Gu Gl) {H : AmbientSpinSystem.{0,u} (Ambient d)}
    (free : ∀ s : H.Site, H.position s ∉ frontier (F.configuration i a).support) :
    ∀ s : H.Site, H.position s ∉ frontier q.support := by
  rw [CA.support]
  exact free

/-- The replacement disk of a standard configuration with the completed arms
at every thickness up to `2*m*r`. The disk is the same for all thicknesses
and is tame with radius `16*m*r`. -/
theorem exists_thickness_family_arm_frame {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ a, 0 < a → a ≤ 2*(m*r) →
        ∃ J : SmoothDiskEmbedding (n+1), ArmFrameAt F J p.configuration a := by
  have hmr := mul_pos hm hr
  have hc := rawRecipeReplacementConstant_pos n
  have hscale : 16*(m*r) ≤ rawRecipeReplacementConstant n*b := by
    have hh := mul_le_mul_of_nonneg_left hlarge hc.le
    dsimp [rawRecipeSmoothThreshold] at hh
    rw [max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hh
    have he : rawRecipeReplacementConstant n*(4*(4*m)/rawRecipeReplacementConstant n*r) =
        16*(m*r) := by field_simp; ring
    rw [he] at hh
    exact hh
  have hSa : 16*(m*r) ≤ 2*rawRecipeReplacementConstant n*b := by
    nlinarith [mul_pos hc p.thickness_pos]
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses_capControl
  have hT : F.IsTameBoundary (16*(m*r)) := htame.mono (by positivity) hSa
  have hreach' : HasReach (F.equator (Fin.last n)) (16*(m*r)) :=
    fun x hx => hreach x (thickening_mono hSa _ hx)
  refine ⟨F,hT,hreach',?_⟩
  intro a ha ha2
  have h8 : 8*a ≤ 16*(m*r) := by linarith
  obtain ⟨hstrong,_,_⟩ := hrecipe (2*a) (by positivity) (by linarith)
  obtain ⟨_,⟨ρ₁,η₁,Ku⟩,⟨ρ₂,η₂,Kl⟩⟩ := hrecipe a ha (by linarith)
  have hT8 : F.IsTameBoundary (8*a) := hT.mono (by positivity) h8
  have hreach8 : HasReach (F.equator (Fin.last n)) (8*a) :=
    fun x hx => hreach' x (thickening_mono h8 _ hx)
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  refine ⟨F.smoothInnerDisk normal hR hTube ha (by linarith) hcurv,hT8,hreach8,?_,?_,?_⟩
  · obtain ⟨Gu,Gl,q,hGu,hGl,HA⟩ := completedArms_of_capControl F (Fin.last n) normal hTube hcurv
      hR ha h8 (by positivity : 0 < a/20) Ku Kl
    have hocc := HA.occupied
    rw [show 4*(a/20) = a/5 by ring] at hocc
    exact ⟨Gu,Gl,q,HA.stronger.trans hstrong,HA.occupied.image,hocc,HA,normal,ρ₁,η₁,ρ₂,η₂,
      hGu,hGl⟩
  · have h1 := Ku.eta_pos
    have h2 := Kl.eta_pos
    have e1 : a/(16*η₁)*(16*η₁) = a := by field_simp
    have e2 : a/(16*η₂)*(16*η₂) = a := by field_simp
    obtain ⟨Gu,hGu⟩ := exists_roundedTube_disk F normal
      (EuclideanSpace.single (Fin.last n) (1:ℝ)) (norm_pole (Fin.last n)) hcurv hTube
      Ku.eta_pos Ku.eta_small (by linarith : 4*η₁ ≤ 16*η₁) Ku.radius_pos
      (by positivity : 0 < a/(16*η₁)) (by rw [e1]; linarith)
    obtain ⟨Gl,hGl⟩ := exists_roundedTube_disk F normal
      (-EuclideanSpace.single (Fin.last n) (1:ℝ)) (norm_neg_pole (Fin.last n)) hcurv hTube
      Kl.eta_pos Kl.eta_small (by linarith : 4*η₂ ≤ 16*η₂) Kl.radius_pos
      (by positivity : 0 < a/(16*η₂)) (by rw [e2]; linarith)
    have Su : HoleSandwich F normal (EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_pole (Fin.last n)) a ρ₁ η₁ Gu.image := by
      rw [hGu]
      exact roundedTube_sandwich F normal _ _ Ku.eta_pos (by linarith) Ku.radius_pos
        (by positivity) e1
    have Sl : HoleSandwich F normal (-EuclideanSpace.single (Fin.last n) (1:ℝ))
        (norm_neg_pole (Fin.last n)) a ρ₂ η₂ Gl.image := by
      rw [hGl]
      exact roundedTube_sandwich F normal _ _ Kl.eta_pos (by linarith) Kl.radius_pos
        (by positivity) e2
    obtain ⟨q,HA⟩ := completedArms_of_sandwich F normal (Fin.last n) hTube hcurv hR ha h8
      (by positivity : 0 < a/20) Ku Kl Gu Gl Su Sl
    have hocc := HA.occupied
    rw [show 4*(a/20) = a/5 by ring] at hocc
    exact ⟨Gu,Gl,q,HA.stronger.trans hstrong,HA.occupied.image,hocc,HA,normal,ρ₁,η₁,ρ₂,η₂,
      h1,h2,Ku.radius_pos,Kl.radius_pos,hGu,hGl⟩
  · intro Gu Gl δ c₁ c₂ c₃ c₄ hδ k1 k2 k3 k4 Su Sl
    obtain ⟨q,HA⟩ := completedArms_of_metricSandwich F normal (Fin.last n) hTube hcurv hR ha h8
      hδ k1 k2 k3 k4 Gu Gl Su Sl
    exact ⟨q,HA.stronger.trans hstrong,HA.occupied.image,HA.occupied,HA⟩

/-- The site-free thickness of Theorem 9.13. The replacement disk `F` is
fixed by the standard configuration. For every spin system there is a
thickness `a` strictly between `m*r` and `2*m*r` such that no site lies on
the frontier of the support at thickness `a`, and the completed arms over
`F` at this thickness are available in all three forms. -/
theorem exists_site_free_arm_frame {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ a ∈ Ioo (m*r) (2*(m*r)),
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) ∧
          ∃ J : SmoothDiskEmbedding (n+1), ArmFrameAt F J p.configuration a := by
  have hmr := mul_pos hm hr
  obtain ⟨F,hT,hreach,family⟩ := exists_thickness_family_arm_frame hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  exact ReverseSiteFreeThickness.exists_site_free_thickness_of_family F (Fin.last n) H hmr.le
    (by linarith) fun a ha => family a (hmr.trans ha.1) ha.2.le

/-- The uniform completed arms at a site-free thickness. This is the
statement of `exists_uniform_completed_arm_disks` with the thickness `a`
selected in the window, and with no site on the frontier of the support of
the arm configuration. -/
theorem exists_site_free_uniform_completed_arm_disks {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ a ∈ Ioo (m*r) (2*(m*r)),
          ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
            F.IsTameBoundary (8*a) ∧ HasReach (F.equator (Fin.last n)) (8*a) ∧
            Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
            OccupiedCut J (Fin.last n) q (a/5) ∧
            CompletedArms F (Fin.last n) a (a/20) J q Gu Gl ∧
            ∀ s : H.Site, H.position s ∉ frontier q.support := by
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_arm_frame.{u} hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free,J,A⟩ := sel H
  obtain ⟨Gu,Gl,q,h1,h2,h3,CA⟩ := A.uniform
  exact ⟨a,ha,J,Gu,Gl,q,A.tame,A.reach,h1,h2,h3,CA,completedArms_site_free CA free⟩

/-- The isotropic completed arms at a site-free thickness. -/
theorem exists_site_free_isotropic_completed_arm_disks {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ a ∈ Ioo (m*r) (2*(m*r)),
          ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
            F.IsTameBoundary (8*a) ∧ HasReach (F.equator (Fin.last n)) (8*a) ∧
            Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
            OccupiedCut J (Fin.last n) q (a/5) ∧
            CompletedArms F (Fin.last n) a (a/20) J q Gu Gl ∧
            (∀ s : H.Site, H.position s ∉ frontier q.support) ∧
            ∃ (normal : F.toImmersedRegion.UnitNormal) (ρu ηu ρl ηl : ℝ),
              0 < ηu ∧ 0 < ηl ∧ 0 < ρu ∧ 0 < ρl ∧
              Gu.image = roundedTube F normal (EuclideanSpace.single (Fin.last n) (1:ℝ))
                (norm_pole (Fin.last n)) ηu (16*ηu) ρu (a/(16*ηu)) ∧
              Gl.image = roundedTube F normal (-EuclideanSpace.single (Fin.last n) (1:ℝ))
                (norm_neg_pole (Fin.last n)) ηl (16*ηl) ρl (a/(16*ηl)) := by
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_arm_frame.{u} hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free,J,A⟩ := sel H
  obtain ⟨Gu,Gl,q,h1,h2,h3,CA,shape⟩ := A.isotropic
  exact ⟨a,ha,J,Gu,Gl,q,A.tame,A.reach,h1,h2,h3,CA,completedArms_site_free CA free,shape⟩

/-- The completed arms for holes with a metric wall at a site-free
thickness. The thickness and the core disk `J` are selected before the
holes. Every pair of admissible holes at this thickness gives both
completed arms, and no site lies on the frontier of the support of the arm
configuration. No state enters. -/
theorem exists_site_free_metric_completed_arm_frame {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ a ∈ Ioo (m*r) (2*(m*r)), ∃ J : SmoothDiskEmbedding (n+1),
          F.IsTameBoundary (8*a) ∧ HasReach (F.equator (Fin.last n)) (8*a) ∧
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) ∧
          ∀ (Gu Gl : SmoothDiskEmbedding (n+1)) (δ c₁ c₂ c₃ c₄ : ℝ), 0 < δ →
            a + δ ≤ c₁ → c₂ < 2*a → a + δ ≤ c₃ → c₄ < 2*a →
            MetricSandwich F (EuclideanSpace.single (Fin.last n) (1:ℝ)) a c₁ c₂ Gu.image →
            MetricSandwich F (-EuclideanSpace.single (Fin.last n) (1:ℝ)) a c₃ c₄ Gl.image →
            ∃ q : Configuration (Ambient (n+1)),
              Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
              OccupiedCut J (Fin.last n) q (4*δ) ∧
              CompletedArms F (Fin.last n) a δ J q Gu Gl ∧
              ∀ s : H.Site, H.position s ∉ frontier q.support := by
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_arm_frame.{u} hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free,J,A⟩ := sel H
  refine ⟨a,ha,J,A.tame,A.reach,free,?_⟩
  intro Gu Gl δ c₁ c₂ c₃ c₄ hδ k1 k2 k3 k4 Su Sl
  obtain ⟨q,h1,h2,h3,CA⟩ := A.metric Gu Gl δ c₁ c₂ c₃ c₄ hδ k1 k2 k3 k4 Su Sl
  exact ⟨q,h1,h2,h3,CA,completedArms_site_free CA free⟩

/-- The rounded metric holes at a site-free thickness. The thickness and
the core disk are selected first. If at this thickness the zero sublevels
of the two rounded wall functions are images of smooth disks, these disks
give both completed arms with separation `a/4`. -/
theorem exists_site_free_rounded_metric_completed_arms {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (4*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (16*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (16*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ a ∈ Ioo (m*r) (2*(m*r)), ∃ J : SmoothDiskEmbedding (n+1),
          F.IsTameBoundary (8*a) ∧ HasReach (F.equator (Fin.last n)) (8*a) ∧
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) ∧
          ∀ (Gu Gl : SmoothDiskEmbedding (n+1)) (V : Ambient (n+1) → ℝ),
            {x | V x ≤ 0} = cthickening a (range F.boundaryMap) →
            Gu.image = {x | roundedMax (a^2/8)
              (patchWall (F.upperPatch (Fin.last n)) (3/2*a)) V x ≤ 0} →
            Gl.image = {x | roundedMax (a^2/8)
              (patchWall (F.lowerPatch (Fin.last n)) (3/2*a)) V x ≤ 0} →
            ∃ q : Configuration (Ambient (n+1)),
              Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
              OccupiedCut J (Fin.last n) q a ∧
              CompletedArms F (Fin.last n) a (a/4) J q Gu Gl ∧
              ∀ s : H.Site, H.position s ∉ frontier q.support := by
  have hmr := mul_pos hm hr
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_arm_frame.{u} hm hr p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free,J,A⟩ := sel H
  refine ⟨a,ha,J,A.tame,A.reach,free,?_⟩
  intro Gu Gl V hV hGu hGl
  obtain ⟨q,h1,h2,h3,CA⟩ := A.rounded_metric (hmr.trans ha.1) Gu Gl V hV hGu hGl
  exact ⟨q,h1,h2,h3,CA,completedArms_site_free CA free⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ArmFrameAt.uniform,
      ``ExtendibilityPaper.SectionNine.ArmFrameAt.rounded_metric,
      ``ExtendibilityPaper.SectionNine.completedArms_site_free,
      ``ExtendibilityPaper.SectionNine.exists_thickness_family_arm_frame,
      ``ExtendibilityPaper.SectionNine.exists_site_free_arm_frame,
      ``ExtendibilityPaper.SectionNine.exists_site_free_uniform_completed_arm_disks,
      ``ExtendibilityPaper.SectionNine.exists_site_free_isotropic_completed_arm_disks,
      ``ExtendibilityPaper.SectionNine.exists_site_free_metric_completed_arm_frame,
      ``ExtendibilityPaper.SectionNine.exists_site_free_rounded_metric_completed_arms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_site_free_arm_frame
#print axioms ExtendibilityPaper.SectionNine.exists_site_free_rounded_metric_completed_arms
