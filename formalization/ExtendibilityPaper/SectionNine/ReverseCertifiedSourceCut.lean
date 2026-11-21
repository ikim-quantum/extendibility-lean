import ExtendibilityPaper.SectionNine.ReverseMetricArmSourceCut
import ExtendibilityPaper.SectionNine.ReverseRecipePhysicalConclusion

/-! The two disjoint cut shells on the doubled source used by the
physical reverse-extendibility theorem. The holes, thickness, enclosure
and occurrences are those of the certified recipe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry MicroRecipe ReverseArmSourceCut ReverseCompletedArm

variable {n : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n+2)}
  {q p : Configuration (Geometry.Ambient (n+2))} {a τ : ℝ} {ha : 0 < a}

local notation "i₀" => Fin.last (n+1)
local notation "pole" => (EuclideanSpace.single i₀ (1:ℝ) : Geometry.Ambient (n+2))

/-- Every enclosure of the certified arms has a cut into two full shells
and a central tube. Both enlarged holes are ambient images of the original
certified holes. The innermost part of each shell is the corresponding
rounded polar cap in the same round coordinates of the core. -/
theorem certifiedPair_sourceCut (Z : CertifiedArmsAt F J Gu Gl q p a ha τ)
    {center : Geometry.Ambient (n+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    ∃ (Θ : Geometry.Ambient (n+2) ≃ₘ[ℝ] Geometry.Ambient (n+2)) (c : ℝ)
      (I : Bool → SmoothDiskEmbedding (n+2)), 0 < c ∧ c ≤ 1/16 ∧
      (∀ k, ∃ Ξ : Geometry.Ambient (n+2) ≃ₘ[ℝ] Geometry.Ambient (n+2),
        I k = (cond k Gl Gu).postcompose Ξ) ∧
      SourceCut (certifiedPair Z hL big) (fun k => cond k Gl Gu) I Θ
        (fun k => cond k (cutBall (-pole) (norm_neg_pole i₀) c c) (cutBall pole (norm_pole i₀) c c)) ∧
      ∀ k, ∃ col, FaceCollar (I k) Θ
        (cond k (cutBall (-pole) (norm_neg_pole i₀) c c) (cutBall pole (norm_pole i₀) c c)) col := by
  obtain ⟨hR,ν,curv,inj⟩ := Z.tame
  exact exists_metric_arm_sourceCut F ν inj curv i₀ hR ha (by linarith)
    (show 0 < a/20 by positivity) (show a < 5*a/4 by linarith)
    (certified_arms_twentieth Z) Z.upper_sandwich Z.lower_sandwich hL big

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_sourceCut
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_sourceCut
