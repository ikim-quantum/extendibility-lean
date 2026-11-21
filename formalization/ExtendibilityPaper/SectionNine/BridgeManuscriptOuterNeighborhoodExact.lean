import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridgesExact
import ExtendibilityPaper.SectionNine.BridgeManuscriptOuterNeighborhoodEnds

/-! Lemma 9.4 with the neighborhood clause of the manuscript at every time.

The hypotheses are those of `manuscript_deforming_bridges`. Along the path
of that lemma, at every time, each outer sphere `A.outerSphere i` of the
first source is embedded onto the frontier of a disk bounded by a tame
embedded hypersurface at the radius `R` of the bridges, an open
neighborhood of the sphere in the source is mapped into that disk, and the
two disks are at distance at least `δ`, for every `δ ≥ 0` satisfied at the
endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
variable {Ma Na : Type*} [TopologicalSpace Ma] [ChartedSpace (EuclideanHalfSpace d) Ma]
  [TopologicalSpace Na] [ChartedSpace (Ambient (d-1)) Na] [CompactSpace Na]
variable {Ma' Na' : Type*} [TopologicalSpace Ma'] [ChartedSpace (EuclideanHalfSpace d) Ma']
  [TopologicalSpace Na'] [ChartedSpace (Ambient (d-1)) Na'] [CompactSpace Na']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ : ℝ}

/-- Lemma 9.4 with outer boundaries that remain standard in the sense of
the manuscript, including the neighborhood clause, at every time. -/
theorem manuscript_deforming_bridges_literal (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (ann : Bool → ImmersedRegion d Ma Na) (ann' : Bool → ImmersedRegion d Ma' Na')
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annRange' : ∀ i, range (ann' i).map = (C.outer i).image \ interior (C.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R) (annTame' : ∀ i, IsTameEmbedding (ann' i) R)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (fill' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      (∀ i, IsOpen (range (labels i)) ∧ b.inclusion '' range (labels i) = A.outerSphere i) ∧
      ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = e.point q ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
        ∀ t, StandardOuterSlice labels δ (H t) ∧ LiteralStandardSlice A.outerSphere δ (H t) := by
  obtain ⟨e,labels,start,finish,connection⟩ := manuscript_deforming_bridges hd p q round round'
    A C ann ann' annRange annRange' annTame annTame' fill fill' pos gap gap'
  exact ⟨e,labels,start,finish,A.labels_open start,A.literal_path start connection⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_literal do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_literal
