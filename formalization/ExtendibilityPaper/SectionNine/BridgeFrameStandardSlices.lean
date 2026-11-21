import ExtendibilityPaper.SectionNine.BridgeFrameStandardSolid

/-! Every time slice of the fixed-radius deformation has a regular path
to a construction model with both of its actual marked fillings fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] {N N' : Type*} [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M'] [T2Space M'] [IsManifold (𝓡∂ d) ∞ M']

theorem deforming_standard_tame_bridges [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : RegularBridgePresentation a b profile V) (Z : RegularBridgePresentation c e profile V)
    (P : SolidProfile profile V) {δ : ℝ} (hδ : 0≤δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        Nonempty (RegularBridgePresentation U W profile V) ∧
        ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨A,ha,hb,move⟩ := standard_solid_bridge_deformation hd a b c e L Z P hδ hsep hsep'
  refine ⟨A,ha,hb,fun p q hp hq => ?_⟩
  obtain ⟨Γ,hΓ⟩ := move p q hp hq
  refine ⟨Γ,fun t => ?_⟩
  obtain ⟨U,W,hu,hw,gap⟩ := hΓ t
  obtain ⟨T,_,_,_⟩ := presentation_from_solid_model U W L.chart P (L.near_mark.trans hu.symm) (L.far_mark.trans hw.symm)
  exact ⟨U,W,hu,hw,⟨T⟩,gap⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
