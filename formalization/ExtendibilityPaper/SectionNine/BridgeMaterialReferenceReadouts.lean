import ExtendibilityPaper.SectionNine.BridgeMaterialReferenceSheets

/-! A regular extension near an attachment is tested on the occupied parts of
the three original disks. No formula needs to be extended across a missing hole. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference
open ExtendibilityPaper.Geometry ThreeDiskReference
variable {m : ℕ} {W B : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m+1)) W]
  [TopologicalSpace B] [ChartedSpace (Ambient ((m+1)-1)) B]
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
variable (A : BallMatch f (refMiddle m) h (refEnd m)) (X : Bool → SmoothDiskEmbedding (m+1))
  (E : W ≃ₜ ↥(Attachment.punctured f h X)) (g : ImmersedRegion (m+1) W B)
local notation "V" => Ambient (m+1)

/-- Test the two-sided seam formula only on original disk points which occur
in the punctured bridge and land in the chosen reference neighborhood. -/
def CommonExtension (raw : Option Bool → V → V) (q : Attachment f h) : Prop :=
  ∃ (k : V → V) (U : Set V), U ∈ 𝓝 (A.ballPoint q) ∧ ContDiffAt ℝ ∞ k (A.ballPoint q) ∧
    RegularAt k (A.ballPoint q) ∧ ∀ i v, v ∈ closedBall 0 1 →
      includeDisk f h i v ∈ Attachment.punctured f h X →
      placeDisk (refPole m).val i (diskMatch A i v) ∈ U →
      k (placeDisk (refPole m).val i (diskMatch A i v)) = raw i v

theorem readout_of_commonExtension (raw : Option Bool → V → V)
    (values : ∀ x i v, v ∈ closedBall 0 1 → includeDisk f h i v = (E x).val → raw i v = g.map x)
    {x : W} (seam : CommonExtension A X raw (E x).val) :
    HasPhysicalReadout g (A.puncturedPoint X ∘ E) x := by
  obtain ⟨k,U,near,sk,rk,agrees⟩ := seam
  refine ⟨k,sk,rk,?_⟩
  let j := A.puncturedPoint X ∘ E
  have cj : Continuous j := (A.isEmbedding_puncturedPoint (X:=X)).continuous.comp E.continuous
  have nh : ∀ᶠ y in 𝓝 x, j y ∈ U := cj.continuousAt.eventually near
  filter_upwards [nh] with y hy
  have hb := A.ballPoint_mem (E y).val
  rw [←pieces_cover (p:=(refPole m).val)] at hb
  have hi : ∃ i, j y ∈ body (refPole m).val i := by
    rcases hb with (he|hm)|he
    · exact ⟨some false,he⟩
    · exact ⟨none,hm⟩
    · exact ⟨some true,he⟩
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hv,rep⟩ := recover_representative A i (E y).val hi
  have pos := (place_representative A i hv).symm.trans (congrArg A.ballPoint rep)
  change k (j y) = g.map y
  exact (congrArg k pos.symm).trans ((agrees i _ hv (rep.symm ▸ (E y).property)
    (pos.symm ▸ hy)).trans (values y i _ hv rep))

/-- Assemble the presentation on the original smooth material manifold from
one-sheet derivatives and common ambient extensions at the shared points. -/
def presentation_of_disk_maps (Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image⊆ball 0 1) (insideY : ∀ i, (Y i).image⊆ball 0 1)
    (holes : ∀ i, A.C i '' (X i).image=(Y i).image)
    (raw : Option Bool → V → V)
    (values : ∀ x i v, v ∈ closedBall 0 1 → includeDisk f h i v = (E x).val → raw i v = g.map x)
    (single : ∀ i v, v ∈ closedBall 0 1 → includeDisk f h i v ∈ Attachment.punctured f h X →
      ¬Shared f h (includeDisk f h i v) → ContDiffAt ℝ ∞ (raw i) v ∧ RegularAt (raw i) v)
    (seams : ∀ q ∈ Attachment.punctured f h X, Shared f h q → CommonExtension A X raw q) :
    PuncturedPresentation (m+1) W B :=
  A.materialPresentation X Y insideX insideY holes E g
    (physical_readouts A X E g raw values single (fun x shared =>
      readout_of_commonExtension A X E g raw values (seams _ (E x).property shared)))

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference.readout_of_commonExtension,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference.presentation_of_disk_maps] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
