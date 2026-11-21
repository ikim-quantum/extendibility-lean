import ExtendibilityPaper.SectionNine.BridgeFrameOuterClearance
import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube
import ExtendibilityPaper.Geometry.SmoothDiskNormalCollar

/-! Smooth physical disk families supply all intermediate end radii used
in the quantitative deformation theorem, in either geometric convention. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  {bd : SmoothBoundary d M N} {R δ : ℝ}

theorem OuterControl.of_embedded_tube (c : OuterControl) (F : SmoothDiskEmbedding d) {r : ℝ}
    (h : F.IsTameBoundary r) : c.holds F r := by
  cases c with
  | twoSidedTube => exact h
  | inwardCollar =>
    obtain ⟨hr,n,hc,hi⟩ := h
    exact F.isTame_of_normalTube n hr hc hi

theorem tame_outer_deformation_of_smooth_fillings (control : OuterControl)
    (p q : TameParameterSpace.Point bd R) (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (a b : ∀ t, MarkedAnnularEnd (G t))
    (ha : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((a z.1).mark (z.2,1))))
    (hb : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((b z.1).mark (z.2,1))))
    (sa : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : unitInterval × RoundBall.Source d => (a z.1).outer.map z.2))
    (sb : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : unitInterval × RoundBall.Source d => (b z.1).outer.map z.2))
    (edge : ∀ t, t=0 ∨ t=1 → control.holds (a t).outer R ∧ control.holds (b t).outer R)
    (hδ : 0≤δ) (dis : 0<δ → ∀ t, Disjoint (a t).outer.image (b t).outer.image)
    (left : ∀ x∈(a 0).outer.image, ∀ y∈(b 0).outer.image, δ≤dist x y)
    (right : ∀ x∈(a 1).outer.image, ∀ y∈(b 1).outer.image, δ≤dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1≤k ∧
      ∃ U W : MarkedAnnularEnd (Γ t).f, TracksOuterEnds (a s) (b s) U W k ∧
        control.holds U.outer R ∧ control.holds W.outer R ∧
          ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨u,hu,ua⟩ := uniform_outer_tube (fun s => (a s).outer) sa
  obtain ⟨v,hv,vb⟩ := uniform_outer_tube (fun s => (b s).outer) sb
  have hρ := lt_min hu hv
  exact fixed_scale_with_tame_outer_boundaries control p q G hs h₀ h₁ a b ha hb hρ
    (fun s => ⟨control.of_embedded_tube _ ((ua s).mono hρ (min_le_left _ _)),
      control.of_embedded_tube _ ((vb s).mono hρ (min_le_right _ _))⟩) edge hδ dis left right

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.tame_outer_deformation_of_smooth_fillings
