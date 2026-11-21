import ExtendibilityPaper.SectionNine.BridgeFrameSplitMaterial

/-! For both zero and positive clearance, two marked bridge realizations of
one construction profile are connected at the prescribed tame radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}

/-- A zero requested gap permits arbitrarily overlapping or identical
closed fillings at either end configuration. The two original material
markings are fixed throughout on the first source. -/
theorem compare_material_bridges (hd : 2≤d) (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (B : MaterialBridgeChart a b profile V) (E : MaterialBridgeChart c e profile V)
    {δ : ℝ} (hδ : 0≤δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    Nonempty (MatchedPathPair f f' a.source b.source c.source e.source a.outer.image b.outer.image
      c.outer.image e.outer.image δ) := by
  rcases eq_or_lt_of_le hδ with h|h
  · subst δ
    obtain ⟨L⟩ := separate_material_bridge B
    obtain ⟨Z⟩ := separate_material_bridge E
    exact compare_standard_presentations hd a b c e L Z
  · exact compare_constructed_bridges hd a b c e B E h hsep hsep'

/-- The full clearance conclusion for material bridges in a common rounded
construction model, with the actual original sheets retained at every time. -/
theorem standard_bridge_deformation_at_clearance [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (B : MaterialBridgeChart a b profile V) (E : MaterialBridgeChart c e profile V)
    {δ : ℝ} (hδ : 0≤δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ L Z : MarkedAnnularEnd (Γ t).f, L.mark=a.mark ∧ Z.mark=b.mark ∧
        ∀ x∈L.outer.image, ∀ y∈Z.outer.image, δ≤dist x y := by
  obtain ⟨K⟩ := compare_material_bridges hd a b c e B E hδ hsep hsep'
  obtain ⟨T,hT⟩ := K.connect
  exact ⟨K.alignment,K.near_mark,K.far_mark,fun p q hp hq => T.fixed_scale a b p q hp
    (fun x => (hT x).trans (hq x)) hδ⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
