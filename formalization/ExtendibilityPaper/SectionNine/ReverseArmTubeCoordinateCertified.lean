import ExtendibilityPaper.SectionNine.ReverseArmTubeCoordinateHandle
import ExtendibilityPaper.SectionNine.ReverseCertifiedSourceCut

/-! # The handle presentation of the certified doubled source

The cut of the doubled source of the certified recipe into two full shells
and a tube is a standard handle presentation: the shells are the annular
pieces, the collars are the collars of the two faces in normal form, and
the cylinder coordinate is the tube coordinate of the round core. The cut
witnesses are those of `certifiedPair_sourceCut`. Only the cut itself is
used, not its existential collars. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry MicroRecipe ReverseArmSourceCut ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseArmTube
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

variable {n : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n+2)}
  {q p : Configuration (Geometry.Ambient (n+2))} {a τ : ℝ} {ha : 0 < a}

/-- The doubled source of the certified arms has a standard handle
presentation, for every enclosure. -/
theorem certifiedPair_handlePresentation (Z : CertifiedArmsAt F J Gu Gl q p a ha τ)
    {center : Geometry.Ambient (n+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    letI := (certifiedPair Z hL big).atlas.chartedSpace
    letI := (certifiedPair Z hL big).atlas.boundaryChartedSpace
    Nonempty (StandardHandlePresentation (m := n+1) (certifiedPair Z hL big).region) := by
  obtain ⟨Θ,c,I,cpos,csmall,_,S,_⟩ := certifiedPair_sourceCut Z hL big
  exact exists_handlePresentation (m := n+1) S cpos cpos (by linarith)

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_handlePresentation
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_handlePresentation
