import ExtendibilityPaper.SectionNine.ReverseArmSourceCutSource
import ExtendibilityPaper.SectionNine.ReverseEquatorialMarkedRecipe

/-! # The cut of the doubled arm source in the selected recipe of Theorem 9.13

The smooth replacement of an actual standard recipe is one disk which has
both the controlled caps about the two poles and the half-ball chart of
its marked equatorial cut. The two existing statements are for the same
construction, the similarity of the normalized replacement disk, and are
proved together here.

For this disk the holes of the completed arms are the rounded normal tubes
over the caps, so they lie between the sharp tubes, and the half-ball
chart supplies the round coordinates of the core. Hence all hypotheses of
`exists_arm_sourceCut` hold: for every round ball containing the closed
support the doubled source of the two completed arms is cut into two full
shells, each between the outer ball and a smoothly embedded disk, and an
open tube over the part of the core between the two rounded cuts. Each
enlarged hole has the collar chart of its marked face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open SmoothedRoundedLens NormalizedSmoothReplacement
open ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.SectionNine.ReverseEquatorialHalf
open scoped InnerProductSpace
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

local notation "e" => (EuclideanSpace.single (Fin.last d) (1:ℝ) : Ambient (d+1))

/-- The smooth replacement of an actual recipe with its marked equatorial
cut and with controlled caps about both poles at every admissible
thickness, for one and the same disk. -/
theorem exists_smoothReplacement_capControl_markedCut [NeZero d] (haScale : a ≤ p.scale) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      (∃ w cl : ℝ, Nonempty (MarkedEquatorialCut F w cl)) ∧
      ∀ b, 0 < b → b ≤ smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        (∃ ρs ηs : ℝ, CapControl F e (norm_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) ∧
        (∃ ρs ηs : ℝ, CapControl F (-e) (norm_neg_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) := by
  obtain ⟨J,hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  let f := p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower
  let g := p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper
  have ht : 0 < a/p.scale := div_pos p.thickness_pos p.scale_pos
  have ht1 : a/p.scale ≤ 1 := (div_le_one p.scale_pos).mpr haScale
  let F₀ := replacementDiskEmbedding d (a/p.scale) ht ht1 f g hf hg hfg horder
  let L := coordinateRotation J
  let F := F₀.similarity 0 p.scale p.scale_pos L
  have htame₀ := replacementDiskEmbedding_isTameBoundary d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hscale : p.scale*(2*smoothedReplacementConstant d*(a/p.scale))=
      2*smoothedReplacementConstant d*a := by field_simp [p.scale_pos.ne']
  refine ⟨F,?_,?_,?_⟩
  · have h := SmoothDiskEmbedding.IsTameBoundary.similarity F₀ 0 p.scale p.scale_pos L htame₀
    rw [hscale] at h
    exact h
  · exact ⟨_,_,⟨(markedReplacementEquatorialCut d (a/p.scale) ht ht1 f g hf hg hfg horder).similarity
      0 p.scale p.scale_pos L⟩⟩
  · intro b hb hba
    have hb' : 0 < b/p.scale := div_pos hb p.scale_pos
    have hba' : b/p.scale ≤ smoothedReplacementConstant d*(a/p.scale) := by
      calc
        b/p.scale ≤ (smoothedReplacementConstant d*a)/p.scale :=
          div_le_div_of_nonneg_right hba p.scale_pos.le
        _ = _ := by ring
    have hstrong := configuration_stronger d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    have hbscale : p.scale*(b/p.scale)=b := mul_div_cancel₀ b p.scale_pos.ne'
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
theorem exists_smoothReplacement_all_thicknesses_capControl_markedCut [NeZero d] :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      (∃ w cl : ℝ, Nonempty (MarkedEquatorialCut F w cl)) ∧
      ∀ b, 0 < b → b ≤ rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        (∃ ρs ηs : ℝ, CapControl F e (norm_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) ∧
        (∃ ρs ηs : ℝ, CapControl F (-e) (norm_neg_pole (Fin.last d)) b (b/20) (3/8*b) ρs ηs) := by
  obtain ⟨F,htame,hcut,hconfig⟩ :=
    p.cappedRecipe.exists_smoothReplacement_capControl_markedCut p.cappedRecipe_thickness_le_scale
  have hsmall : 0 < 2*rawRecipeReplacementConstant d*a := by
    have hc := rawRecipeReplacementConstant_pos d
    have ha := p.thickness_pos
    positivity
  have hradius : 2*rawRecipeReplacementConstant d*a ≤
      2*smoothedReplacementConstant d*p.cappedThickness := by
    linarith [p.cappedReplacement_budget]
  refine ⟨F,htame.mono hsmall hradius,hcut,?_⟩
  intro b hb hba
  obtain ⟨hs,hu,hl⟩ := hconfig b hb (hba.trans p.cappedReplacement_budget)
  exact ⟨hs.trans p.cappedRecipe_configuration_stronger,hu,hl⟩

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness
open ExtendibilityPaper.SectionNine.ReverseActualArmSource
open scoped InnerProductSpace Manifold ContDiff

/-- The cut of the doubled arm source in the selected physical recipe of
Theorem 9.13. From the original standard configuration at sufficiently
large scale there are the smooth replacement `F`, the inward core `J`, the
two holes `Gu`, `Gl` and the stronger configuration `q` with its completed
arms. For every round ball containing the closed support the doubled
source `armPair` of the two completed arms is cut along two smoothly
embedded disks `I false ⊇ Gu` and `I true ⊇ Gl`, each the image of the
original hole under a diffeomorphism of the ambient space, with the two
cut balls of the round core as material sets. -/
theorem exists_recipe_arm_sourceCut {n : ℕ} [NeZero n] {m r b R : ℝ} (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1)))
      (CA : CompletedArms F (Fin.last n) (m*r) (m*r/20) J q Gu Gl),
      Configuration.Stronger q p.configuration ∧
      ∀ (center : Ambient (n+1)) (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball center L),
        ∃ (Θ : Diffeomorph (𝓡 (n+1)) (𝓡 (n+1)) (Ambient (n+1)) (Ambient (n+1)) ∞) (c η : ℝ)
          (I : Bool → SmoothDiskEmbedding (n+1)),
          0 < c ∧ c ≤ 1/16 ∧ 0 < η ∧ η ≤ 1/16 ∧
          (∀ k, ∃ Ξ : Diffeomorph (𝓡 (n+1)) (𝓡 (n+1)) (Ambient (n+1)) (Ambient (n+1)) ∞,
            I k = (cond k Gl Gu).postcompose Ξ) ∧
          SourceCut
            (armPair F (Fin.last n) CA (mul_pos hm hr) (div_pos (mul_pos hm hr) (by norm_num))
              CA.occupied.image hL big)
            (fun k => cond k Gl Gu) I Θ
            (fun k => cond k
              (cutBall (-(EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1)))
                (norm_neg_pole (Fin.last n)) c η)
              (cutBall (EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1))
                (norm_pole (Fin.last n)) c η)) ∧
          ∀ k, ∃ col, FaceCollar (I k) Θ
            (cond k
              (cutBall (-(EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1)))
                (norm_neg_pole (Fin.last n)) c η)
              (cutBall (EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1))
                (norm_pole (Fin.last n)) c η)) col := by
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
  obtain ⟨F,htame,⟨w,cl,⟨E⟩⟩,hrecipe⟩ :=
    p.exists_smoothReplacement_all_thicknesses_capControl_markedCut
  have hT : F.IsTameBoundary (8*(m*r)) := htame.mono (by positivity) hSa
  obtain ⟨hstrong,_,_⟩ := hrecipe (2*(m*r)) (by positivity) (by linarith)
  obtain ⟨_,⟨ρ₁,η₁,Ku⟩,⟨ρ₂,η₂,Kl⟩⟩ := hrecipe (m*r) ha (by linarith)
  obtain ⟨hR,normal,hcurv,hTube⟩ := hT
  obtain ⟨Gu,Gl,q,hGu,hGl,H⟩ := completedArms_of_capControl F (Fin.last n) normal hTube hcurv hR ha
    le_rfl (by positivity : 0 < m*r/20) Ku Kl
  have Su : HoleSandwich F normal (EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1))
      (norm_pole (Fin.last n)) (m*r) ρ₁ η₁ Gu.image := by
    rw [hGu]
    exact roundedTube_sandwich F normal _ (norm_pole (Fin.last n)) Ku.eta_pos
      (by linarith [Ku.eta_small]) Ku.radius_pos ha (mul_one _)
  have Sl : HoleSandwich F normal (-(EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1)))
      (norm_neg_pole (Fin.last n)) (m*r) ρ₂ η₂ Gl.image := by
    rw [hGl]
    exact roundedTube_sandwich F normal _ (norm_neg_pole (Fin.last n)) Kl.eta_pos
      (by linarith [Kl.eta_small]) Kl.radius_pos ha (mul_one _)
  obtain ⟨hball,hsphere,hupper,hlower⟩ := markedCut_chart E
  refine ⟨F,_,Gu,Gl,q,H,H.stronger.trans hstrong,fun center L hL big => ?_⟩
  exact exists_arm_sourceCut F (Fin.last n) normal hTube hcurv hR ha le_rfl
    (by positivity : 0 < m*r/20) Ku Kl Gu Gl Su Sl H E.halfChart hball hsphere hupper hlower hL big

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_capControl_markedCut,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses_capControl_markedCut,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_recipe_arm_sourceCut] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_recipe_arm_sourceCut
