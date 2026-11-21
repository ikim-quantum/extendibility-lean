import ExtendibilityPaper.SectionNine.ReverseCutPhysicalHandle
import ExtendibilityPaper.SectionNine.ReverseCertifiedSourceCut

/-! The handle presentation of the doubled source of the certified arms.

The cut of `certifiedPair_sourceCut` and its two face collars are fixed
first. The round model of the middle is then the closed unit ball off the
two rounded polar caps `cutBall (±pole) c c`, a set which depends only on
the number `c`. For every coordinate `g` of this round model in the sense
of `ModelCoordinate`, the doubled source of the certified arms has a
standard handle presentation whose capped body is the two round caps
together with the physical handle over the image of the round model under
`g`. A disk realization of that set gives the unmarked presentation of the
source as a disk with two holes.

No coordinate `g` and no disk realization are constructed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry MicroRecipe ReverseArmSourceCut ReverseCompletedArm
open ExtendibilityPaper.SectionNine.BridgeSpine ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

variable {n : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n+2)}
  {q p : Configuration (Geometry.Ambient (n+2))} {a τ : ℝ} {ha : 0 < a}

local notation "i₀" => Fin.last (n+1)
local notation "pole" => (EuclideanSpace.single i₀ (1:ℝ) : Geometry.Ambient (n+2))

/-- The doubled source of the certified arms has a cut, with collar charts
of its two faces, such that every coordinate `g` of the round model of the
middle gives a standard handle presentation of the source. Its inner disks
and collars are those of the cut, and its capped body is the two round caps
together with the physical handle over the image of the round model under
`g`. If that explicit set is a disk, the source is a disk with two holes. -/
theorem certifiedPair_physicalHandlePresentation (Z : CertifiedArmsAt F J Gu Gl q p a ha τ)
    {center : Geometry.Ambient (n+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    ∃ (Θ : Geometry.Ambient (n+2) ≃ₘ[ℝ] Geometry.Ambient (n+2)) (c : ℝ)
      (I : Bool → SmoothDiskEmbedding (n+2))
      (col : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (n+1)) (Geometry.Ambient (n+2))),
      0 < c ∧ c ≤ 1/16 ∧
      (∀ k, ∃ Ξ : Geometry.Ambient (n+2) ≃ₘ[ℝ] Geometry.Ambient (n+2),
        I k = (cond k Gl Gu).postcompose Ξ) ∧
      SourceCut (certifiedPair Z hL big) (fun k => cond k Gl Gu) I Θ
        (fun k => cond k (cutBall (-pole) (norm_neg_pole i₀) c c) (cutBall pole (norm_pole i₀) c c)) ∧
      (∀ k, FaceCollar (I k) Θ
        (cond k (cutBall (-pole) (norm_neg_pole i₀) c c) (cutBall pole (norm_pole i₀) c c))
        (col k)) ∧
      ∀ g : Geometry.Ambient (n+2) → ℝ × Geometry.Ambient (n+1),
        ModelCoordinate (m := n+1) Θ
          (fun k => cond k (cutBall (-pole) (norm_neg_pole i₀) c c)
            (cutBall pole (norm_pole i₀) c c)) col g →
        letI := (certifiedPair Z hL big).atlas.chartedSpace
        letI := (certifiedPair Z hL big).atlas.boundaryChartedSpace
        (∃ A : StandardHandlePresentation (m := n+1) (certifiedPair Z hL big).region,
          A.inner = I ∧ A.collar = col ∧
          A.cappedBody = roundCaps (n+1) ∪ physicalHandle '' (g '' (closedBall 0 1 \
            (cutBall pole (norm_pole i₀) c c ∪ cutBall (-pole) (norm_neg_pole i₀) c c)))) ∧
        ((∃ D : Geometry.Ambient (n+2) ≃ₘ[ℝ] (ℝ × Geometry.Ambient (n+1)),
          D '' closedBall 0 1 = roundCaps (n+1) ∪ physicalHandle '' (g '' (closedBall 0 1 \
            (cutBall pole (norm_pole i₀) c c ∪ cutBall (-pole) (norm_neg_pole i₀) c c)))) →
          Nonempty (CertifiedSourcePresentation Z hL big)) := by
  obtain ⟨Θ,c,I,cpos,csmall,images,S,collars⟩ := certifiedPair_sourceCut Z hL big
  choose col C using collars
  refine ⟨Θ,c,I,col,cpos,csmall,images,S,C,fun g H => ?_⟩
  let _ := (certifiedPair Z hL big).atlas.chartedSpace
  let _ := (certifiedPair Z hL big).atlas.boundaryChartedSpace
  refine ⟨⟨physicalHandlePresentation (m := n+1) S C H.middleCoordinate,rfl,rfl,
    model_physicalHandlePresentation_cappedBody (m := n+1) S C H⟩,fun disk => ?_⟩
  exact puncturedPresentation_of_model_disk (m := n+1) S C H disk

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_physicalHandlePresentation
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_physicalHandlePresentation
