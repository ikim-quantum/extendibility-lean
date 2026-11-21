import ExtendibilityPaper.SectionNine.BridgeSphericalCornerChart
import ExtendibilityPaper.SectionNine.BridgeMonotoneCornerEndpoint
import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognition

/-! The smooth-union comparison on the material of an additive fillet.
The two-rim chart and the disk recognition use the very same handle faces. -/
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry SphericalCorner ReferenceFillet

variable {n : ℕ}
local notation "P" => ℝ × Ambient (n+1)
local notation "V" => Ambient ((n+1)+1)
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1
attribute [local instance] SphericalCorner.finrankFact
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace ((n+1)+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (((n+1)+1)-1)) N] [T2Space M] [CompactSpace M]
/-- A full fillet attachment made with the ordinary smooth union in the
normalized physical wall and cap coordinates supplies the unmarked source
for Lemma 9.4. Both rim spheres use the explicit chart. -/
theorem FilletAttachment.puncturedPresentation_of_spherical_union {F G : Bool → SmoothDiskEmbedding ((n+1)+1)}
    {charts : Bool → OpenPartialHomeomorph (ℝ × Ambient (n+1)) (Ambient ((n+1)+1))}
    {S : StandardAttachment (m:=n+1) F G charts} {f : ImmersedRegion ((n+1)+1) M N}
    (B : FilletAttachment S f)
    (round : S.Round) (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)
    {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1/8)
    (within : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (chart n (y,z) ∈ B.cappedBody ↔
        smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1) ≤ 0))
    (outside : ∀ p ∉ chart n '' (univ ×ˢ closedBall (0:Ambient 2) 1),
      p ∈ B.cappedBody ↔ p ∈ handleBody (n+1)) :
    Nonempty (PuncturedPresentation ((n+1)+1) M N) := by
  apply B.puncturedPresentation_of_disk round full
  apply disk_of_union_corner_rounding (I:=𝓡 n) (chart n) contMDiffOn_chart contMDiffOn_chart_symm
    closedBall_subset_source _ _ _ hσ small (B.compact_cappedBody round full).isClosed within outside
  · intro y
    rw [← image_zero_section]
    exact ⟨(y,0),⟨mem_univ _,rfl⟩,rfl⟩
  · intro p hp
    rw [← image_zero_section] at hp
    obtain ⟨⟨y,z⟩,⟨_,hz⟩,rfl⟩ := hp
    obtain rfl : z = 0 := hz
    exact ⟨y,rfl⟩
  · exact fun y _ hz => chart_mem_handleBody y (by linarith)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.puncturedPresentation_of_spherical_union do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the spherical fillet theorem"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.puncturedPresentation_of_spherical_union
