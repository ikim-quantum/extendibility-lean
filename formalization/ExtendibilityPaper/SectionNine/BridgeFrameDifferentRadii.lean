import ExtendibilityPaper.SectionNine.BridgeFrameStandardSlices
import ExtendibilityPaper.SectionNine.BridgeFrameRadiusChange

/-! Comparison of different positive tapers with smoothly compatible
width germs at the two attaching rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] {N N' : Type*} [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M'] [T2Space M'] [IsManifold (𝓡∂ d) ∞ M']

theorem deforming_bridges_of_different_radii [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (w v : ℝ→ℝ) (L : RegularBridgePresentation a b (radiusProfile w) V)
    (Z : RegularBridgePresentation c e (radiusProfile v) V) (hw : ContinuousOn w (Icc 0 1))
    (wp : ∀ s∈Icc (0:ℝ) 1,0<w s) (vp : ∀ s∈Icc (0:ℝ) 1,0<v s)
    (smooth : ContDiffOn ℝ ∞ (fun s => w s/v s) (Ioo 0 1))
    (l r : ℝ→ℝ) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) (lp : ∀ s,0<l s) (rp : ∀ s,0<r s)
    (hn : (fun s => w s/v s)=ᶠ[𝓝[Icc 0 1] 0] l) (hf : (fun s => w s/v s)=ᶠ[𝓝[Icc 0 1] 1] r)
    {δ : ℝ} (hδ : 0≤δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        Nonempty (RegularBridgePresentation U W (radiusProfile w) V) ∧
        ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨u,hu,up,he⟩ := extend_width_quotient _ smooth (fun s hs => div_pos (wp _ hs) (vp _ hs)) l r hl hr lp rp hn hf
  obtain ⟨D⟩ := Z.chart.change_radius u hu up (fun s hs => by rw [he hs,div_mul_cancel₀ _ (vp _ hs).ne'])
  let Q : RegularBridgePresentation c e (radiusProfile w) V := ⟨Z.region,Z.smooth,Z.start,Z.marked,Z.near,Z.far,Z.near_mark,Z.far_mark,D⟩
  exact deforming_standard_tame_bridges hd a b c e L Q (solid_radius_profile w hw wp) hδ hsep hsep'

end ExtendibilityPaper.SectionNine.BridgeFrame
