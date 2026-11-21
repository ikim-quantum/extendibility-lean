import ExtendibilityPaper.SectionNine.ReverseUniformCompletedArmCap

/-! # Uniform completed arms for the standard configurations of Theorem 9.13

The controlled caps of the normalized replacement disk are transported to
the physical scale and kept alongside the strength ordering of the same
disk. At thickness `a` the two caps have separation `a/20`. The two holes
are the rounded normal tubes over these caps. The attaching regions of the
resulting configuration are at distance more than `a/20`, the rim of the
cut of the occupied tube has clearance `a/40`, and each completed arm is
the complement of a smoothly embedded open disk. All constants are
independent of the configuration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm
open scoped InnerProductSpace

section Similarity
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (c : Ambient d) (s : ℝ) (hs : 0 < s)
  (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (n : Ambient d) (hn : ‖n‖ = 1)

theorem nearPatch_similarity :
    nearPatch (F.similarity c s hs L) n = ambientSimilarity c s hs L '' nearPatch F n := by
  unfold nearPatch
  rw [image_image]
  rfl

/-- A controlled cap scales with the disk. -/
theorem capControl_similarity {a δ s₀ ρ η : ℝ} (K : CapControl F n hn a δ s₀ ρ η) :
    CapControl (F.similarity c s hs L) n hn (s*a) (s*δ) (s*s₀) ρ η := by
  refine ⟨K.eta_pos,K.eta_small,K.radius_pos,K.flat,?_,mul_nonneg hs.le K.s_nonneg,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left K.margin (sq_nonneg s)
    have e1 : 2*(s*a)*(s*δ)+(s*δ)^2 = s^2*(2*a*δ+δ^2) := by ring
    have e2 : 3/4*(s*s₀)^2 = s^2*(3/4*s₀^2) := by ring
    rw [e1, e2]
    exact h
  · intro p hout
    rw [nearPatch_similarity]
    apply (Metric.le_infDist ((nearPatch_nonempty F n hn).image _)).mpr
    rintro _ ⟨y,hy,rfl⟩
    change s*s₀ ≤ dist (ambientSimilarity c s hs L (F.boundaryMap p)) (ambientSimilarity c s hs L y)
    rw [ambientSimilarity_dist]
    exact mul_le_mul_of_nonneg_left ((K.far p hout).trans (infDist_le_dist_of_mem hy)) hs.le
  · intro v hv
    rw [nearPatch_similarity]
    obtain ⟨y,hy,hyd⟩ := (isCompact_nearPatch F n).exists_infDist_eq_dist
      (nearPatch_nonempty F n hn) (F.stereographicBoundaryParam n hn v)
    have h1 : infDist (ambientSimilarity c s hs L (F.stereographicBoundaryParam n hn v))
        (ambientSimilarity c s hs L '' nearPatch F n) ≤
          dist (ambientSimilarity c s hs L (F.stereographicBoundaryParam n hn v))
            (ambientSimilarity c s hs L y) := infDist_le_dist_of_mem (mem_image_of_mem _ hy)
    rw [ambientSimilarity_dist, ← hyd] at h1
    have h2 := mul_le_mul_of_nonneg_left (K.near v hv) hs.le
    have e : s*(3/2*a) = 3/2*(s*a) := by ring
    rw [e] at h2
    exact h1.trans h2

end Similarity

theorem inner_pole_last (d : ℕ) (x : Ambient (d+1)) :
    ⟪(EuclideanSpace.single (Fin.last d) (1:ℝ) : Ambient (d+1)),x⟫_ℝ = 1 * x (Fin.last d) := by
  simp [EuclideanSpace.inner_single_left]

theorem inner_neg_pole_last (d : ℕ) (x : Ambient (d+1)) :
    ⟪-(EuclideanSpace.single (Fin.last d) (1:ℝ) : Ambient (d+1)),x⟫_ℝ =
      -1 * x (Fin.last d) := by
  simp [EuclideanSpace.inner_single_left]

end ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open SmoothedRoundedLens NormalizedSmoothReplacement
open ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

local notation "e" => (EuclideanSpace.single (Fin.last d) (1:ℝ) : Ambient (d+1))

/-- The smooth replacement of an actual recipe together with controlled
caps about both poles at every admissible thickness. This is the cap band
of the physical replacement disk: no property of its parametrization is
assumed. -/
theorem exists_smoothReplacement_capControl (haScale : a≤p.scale) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*smoothedReplacementConstant d*a) ∧
      ∀ b, 0<b → b≤smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        (∃ ρs ηs : ℝ, CapControl F e (norm_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) ∧
        (∃ ρs ηs : ℝ, CapControl F (-e) (norm_neg_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) := by
  obtain ⟨J,hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  let f := p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower
  let g := p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper
  have ht : 0<a/p.scale := div_pos p.thickness_pos p.scale_pos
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
    have hstrong := configuration_stronger d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    have hbscale : p.scale*(b/p.scale)=b := mul_div_cancel₀ b p.scale_pos.ne'
    -- the thickness in lens units is far below the side height of the lens
    have hC := (mollifierSecondDerivativeConstant d).coe_nonneg
    have hsm : smoothedReplacementConstant d ≤ 1/2048 := by
      have h := smoothedReplacementConstant_equator d
      have h2 : 1/(36*(mollifierSecondDerivativeConstant d:ℝ)+32) ≤ 1/32 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hsmall : b/p.scale ≤ (a/p.scale)/2048 := by
      have h := mul_le_mul_of_nonneg_right hsm ht.le
      linarith
    have h8 : b/p.scale ≤ 1/8 := by linarith
    have hab : b/p.scale ≤ (a/p.scale)/4/4 := by linarith
    have hρb : (a/p.scale)/32 ≤ (a/p.scale)/4/8 := by linarith
    have e2 : p.scale*(b/p.scale/20) = b/20 := by
      rw [← mul_div_assoc, hbscale]
    have e3 : p.scale*(3/8*(b/p.scale)) = 3/8*b := by
      rw [mul_left_comm, hbscale]
    have cap (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (n : Ambient (d+1)) (hn : ‖n‖ = 1)
        (hlast : ∀ x : Ambient (d+1), inner ℝ n x = τ * x (Fin.last d)) :
        ∃ ρs ηs : ℝ, CapControl F n hn b (b/20) (3/8*b) ρs ηs := by
      have K : ∃ ρs ηs : ℝ, CapControl F₀ n hn (b/p.scale) (b/p.scale/20)
          (3/8*(b/p.scale)) ρs ηs :=
        diskEmbedding_capControl d ((a/p.scale)/32) (by positivity) f g hf hg
          ((a/p.scale)/32) ((a/p.scale)/4) hfg horder (by positivity) (by linarith)
          (by linarith) τ hτ n hn hlast hb' h8 hab hρb
      obtain ⟨ρs,ηs,K⟩ := K
      have K' := capControl_similarity F₀ 0 p.scale p.scale_pos L n hn K
      rw [hbscale, e2, e3] at K'
      exact ⟨ρs,ηs,K'⟩
    refine ⟨?_,cap 1 (Or.inl rfl) e (norm_pole (Fin.last d)) (inner_pole_last d),
      cap (-1) (Or.inr rfl) (-e) (norm_neg_pole (Fin.last d)) (inner_neg_pole_last d)⟩
    constructor
    · have h := image_mono (f := p.coordinateSimilarity J) hstrong.input_subset
      rw [p.coordinateConfiguration_input J hf hg] at h
      have he := F₀.similarity_configuration_input 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
      rw [hbscale] at he
      rw [he]
      exact h
    · have h := image_mono (f := p.coordinateSimilarity J) hstrong.discarded_subset
      rw [p.coordinateConfiguration_discardedSide J hf hg] at h
      have he := F₀.similarity_configuration_discardedSide 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
      rw [hbscale] at he
      rw [he]
      exact h
    · have h := image_mono (f := p.coordinateSimilarity J) hstrong.interior_subset
      rw [p.coordinateConfiguration_C J hf hg horder] at h
      have he := F₀.similarity_configuration_C 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
      rw [hbscale] at he
      rw [he]
      exact h
    · have h := image_mono (f := p.coordinateSimilarity J) hstrong.support_subset
      rw [p.coordinateConfiguration_support J hf hg horder] at h
      have he := F₀.similarity_configuration_support 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
      rw [hbscale] at he
      rw [he]
      exact h

/-- The same statement on the whole thickness window of the recipe. -/
theorem exists_smoothReplacement_all_thicknesses_capControl :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*rawRecipeReplacementConstant d*a) ∧
      ∀b, 0<b → b≤rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        (∃ ρs ηs : ℝ, CapControl F e (norm_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) ∧
        (∃ ρs ηs : ℝ, CapControl F (-e) (norm_neg_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) := by
  obtain ⟨F,htame,hreach,hconfig⟩ :=
    p.cappedRecipe.exists_smoothReplacement_capControl p.cappedRecipe_thickness_le_scale
  have hsmall : 0<2*rawRecipeReplacementConstant d*a := by
    have hc := rawRecipeReplacementConstant_pos d
    have ha := p.thickness_pos
    positivity
  have hradius : 2*rawRecipeReplacementConstant d*a≤
      2*smoothedReplacementConstant d*p.cappedThickness := by
    linarith [p.cappedReplacement_budget]
  refine ⟨F,htame.mono hsmall hradius,hreach.mono hradius,?_⟩
  intro b hb hba
  obtain ⟨hs,hu,hl⟩ := hconfig b hb (hba.trans p.cappedReplacement_budget)
  exact ⟨hs.trans p.cappedRecipe_configuration_stronger,hu,hl⟩

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm

/-- The quantitative scale in Theorem 9.13. From the original standard
configuration at sufficiently large scale one obtains a stronger
configuration with the same core and support as the smooth replacement at
thickness `a`, whose two attaching regions are at distance more than `a/20`.
The inward parallel disk `J` of the core cuts the occupied tube into two
closed arms with rim clearance `a/40`. The two holes `Gu` and `Gl` are
smoothly embedded disks inside the closed support, and each completed arm is
the complement of the interior of one of them. -/
theorem exists_uniform_completed_arm_disks {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
      OccupiedCut J j q (a/5) ∧ CompletedArms F j a (a/20) J q Gu Gl := by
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
  obtain ⟨Gu,Gl,q,_,_,H⟩ := completedArms_of_capControl F (Fin.last n) normal hTube hcurv hR ha
    le_rfl (by positivity : 0 < m*r/20) Ku Kl
  have hocc := H.occupied
  rw [show 4*(m*r/20) = m*r/5 by ring] at hocc
  exact ⟨F,_,Gu,Gl,q,⟨hR,normal,hcurv,hTube⟩,hreach',H.stronger.trans hstrong,
    H.occupied.image,hocc,H⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.capControl_similarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_capControl,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses_capControl,
      ``ExtendibilityPaper.SectionNine.exists_uniform_completed_arm_disks] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_uniform_completed_arm_disks
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses_capControl
