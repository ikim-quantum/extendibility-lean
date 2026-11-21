import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostQuotient

/-! # The geometric inputs of the attachment for every large host ball

For the native merging quotient with its tame marked atlas, and the old host
in any sufficiently large ball, this file collects the geometric inputs of
the attachment theorem: tame atlases of both parents at one radius, the two
seam marks on two spheres, agreement of the boundary points, opposite
normals, and the free outer sphere of the host. Only the tameness of the two
physical disks, their separation and the radius of the bridge atlas enter.
No spin system is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion

variable {d : ℕ} [NeZero d] {O I : Bool → SmoothDiskEmbedding d}
  {T K Wn D : Set (Ambient d)} {r : ℝ}

/-- The seam geometry of the bridge quotient `Q` and the old host of a
placement at the common radius `τ`. -/
def AttachmentGeometry (Q : Overlap T (⋃ j,(O j).image \ interior (I j).image) K Wn D r) (τ : ℝ)
    {o : Ambient d} {L R δ : ℝ} (P : Placement O o L R δ) : Prop :=
  ∃ (AQ : AtlasData Q.phys) (A : AtlasData (Subtype.val : ↥(oldHost O o L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O o L)}),
    AQ.boundarySet={p | Q.phys p ∈ frontier (Q.sheet p).model} ∧
    letI := AQ.chartedSpace
    letI := AQ.boundaryChartedSpace
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ (n : AQ.immersedRegion.UnitNormal) (_ : AQ.immersedRegion.InnerNormalCollar n τ)
      (n' : A.immersedRegion.UnitNormal) (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (E : EndLabels AQ.immersedRegion O),
      AQ.immersedRegion.CurvatureBound n τ ∧ A.immersedRegion.CurvatureBound n' τ ∧
      (∀ j x, (E.lab j x).val ∈ range Q.annulusPoint ∩ Q.phys ⁻¹' Wnᶜ) ∧
      IsOpenEmbedding (E.seamMark P) ∧ IsOpenEmbedding (hostMark P A edge) ∧
      (∀ z, AQ.immersedRegion.boundaryMap (E.seamMark P z)=
        A.immersedRegion.boundaryMap (hostMark P A edge z)) ∧
      (∀ z, n'.map (hostMark P A edge z)= -n.map (E.seamMark P z)) ∧
      ∀ x, outerLabel P A edge x ∉ range (hostMark P A edge)

/-- **The attachment geometry of a placement.** The tame marked atlas of the
bridge quotient at radius `τ` and a placement of the two disks with
`2τ ≤ R`, `2τ ≤ L` and `2τ < δ` give the seam geometry at radius `τ`. -/
theorem attachmentGeometry (Q : Overlap T (⋃ j,(O j).image \ interior (I j).image) K Wn D r)
    {τ : ℝ} (H : HasTameMarkedAtlas Q τ) {o : Ambient d} {L R δ : ℝ} (P : Placement O o L R δ)
    (hτR : 2*τ ≤ R) (hτL : 2*τ ≤ L) (hτδ : 2*τ < δ) : AttachmentGeometry Q τ P := by
  obtain ⟨AQ,edgeQ,labels,_,_,tameQ⟩ := H
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  obtain ⟨hτ,n,hc,⟨u⟩⟩ := tameQ
  obtain ⟨A,edge,tameA⟩ := P.exists_tame_atlas hτ hτR hτL hτδ
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  obtain ⟨_,n',hc',⟨v⟩⟩ := tameA
  obtain ⟨E,onOcc⟩ := endLabels_of_physical AQ labels
  exact ⟨AQ,A,edge,edgeQ,n,u,n',v,E,hc,hc',onOcc,E.seamMark_isOpenEmbedding P,
    hostMark_isOpenEmbedding P A edge,agree_marks P A edge E,
    opposite_marks P A edge E u hτ v hτ,outerLabel_notMem_hostMark P A edge⟩

/-- **Every sufficiently large host ball.** If the two physical disks are
tame at radius `R ≥ 2τ` and farther apart than `δ > 2τ`, then for every centre
there is a radius beyond which the ball is a placement and the seam geometry
holds at radius `τ`. -/
theorem eventually_attachmentGeometry
    (Q : Overlap T (⋃ j,(O j).image \ interior (I j).image) K Wn D r) {τ : ℝ}
    (H : HasTameMarkedAtlas Q τ) {R δ : ℝ} (tame : ∀ j, (O j).IsTameBoundary R) (hδ : 0 < δ)
    (apart : ∀ x ∈ (O false).image, ∀ y ∈ (O true).image, δ < dist x y) (hτR : 2*τ ≤ R)
    (hτδ : 2*τ < δ) (o : Ambient d) :
    ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ P : Placement O o L R δ, AttachmentGeometry Q τ P := by
  obtain ⟨L₀,hL₀⟩ := exists_placement O o tame hδ apart
  refine ⟨max L₀ (2*τ),fun L hL => ?_⟩
  have P := hL₀ L ((le_max_left _ _).trans hL)
  exact ⟨P,attachmentGeometry Q H P hτR ((le_max_right _ _).trans hL) hτδ⟩

end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.attachmentGeometry,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.eventually_attachmentGeometry] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
