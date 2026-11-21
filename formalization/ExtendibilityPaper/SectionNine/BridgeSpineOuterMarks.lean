import ExtendibilityPaper.SectionNine.BridgeFrameShortenEnd
import ExtendibilityPaper.SectionNine.BridgeFrameMarkedPath

/-! Short material collars suffice for fixed-scale deformation. Only the
outer faces of the original marked annuli need lie in their tracked open sets. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N}

theorem shorten_inside_neighborhood (e : MarkedAnnularEnd f) {U : Set M}
    (hu : IsOpen U) (face : ∀ n, e.mark (n,1) ∈ U) :
    ∃ a : MarkedAnnularEnd f, a.outer = e.outer ∧
      (∀ n, a.mark (n,1) = e.mark (n,1)) ∧ a.source ⊆ U := by
  let K := (e.mark ⁻¹' U)ᶜ
  by_cases nonempty : K.Nonempty
  · have compact : IsCompact K := (hu.preimage e.mark.continuous).isClosed_compl.isCompact
    obtain ⟨z,hz,largest⟩ := compact.exists_isMaxOn nonempty
      (show Continuous (fun x : RoundAnnulus.Source d => x.2.val) from continuous_subtype_val.comp continuous_snd).continuousOn
    have top : z.2.val < 1 := lt_of_le_of_ne z.2.property.2 (fun h => hz (by
      have eq : z.2 = 1 := Subtype.ext h
      exact (show z = (z.1,1) from Prod.ext rfl eq) ▸ face z.1))
    let w := (1-z.2.val)/2
    have hw : 0<w := by dsimp [w]; linarith
    have hw' : w≤1 := by dsimp [w]; linarith [z.2.property.1]
    obtain ⟨a,outer,_,rim,_,occ,_⟩ := shorten_material_end e hw hw'
    refine ⟨a 1,outer 1,fun n => rim 1 (n,1) (by change 1-w/2≤1; linarith),?_⟩
    change range (a 1).mark ⊆ U
    rw [occ]
    rintro _ ⟨x,hx,rfl⟩
    by_contra bad
    have bound : x.2.val ≤ z.2.val := largest (show x∈K from bad)
    change 1-w ≤ x.2.val at hx
    dsimp [w] at hx
    linarith
  · refine ⟨e,rfl,fun _ => rfl,?_⟩
    rintro _ ⟨x,rfl⟩
    by_contra bad
    exact nonempty ⟨x,bad⟩

/-- The material labels at every point of both original outer spheres
survive the passage from a tracked regular path to a fixed-scale tame path. -/
theorem fixed_scale_of_outer_neighborhoods [CompactSpace M] [T2Space M]
    [IsManifold (𝓡 (d-1)) ∞ N] (e v : MarkedAnnularEnd f) {U V : Set M}
    {δ : ℝ} (P : TrackedMaterialPath f U V e.outer.image v.outer.image δ)
    (near : ∀ n, e.mark (n,1) ∈ interior U) (far : ∀ n, v.mark (n,1) ∈ interior V)
    {bd : SmoothBoundary d M N} {R : ℝ} (p q : TameParameterSpace.Point bd R)
    (start : ∀ x, f.map x = p.f.map x) (finish : ∀ x, (P.region 1).map x = q.f.map x)
    (hδ : 0≤δ) :
    ∃ Γ : Path p q, ∀ t, ∃ a b : MarkedAnnularEnd (Γ t).f,
      (∀ n, a.mark (n,1) = e.mark (n,1)) ∧ (∀ n, b.mark (n,1) = v.mark (n,1)) ∧
      ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y := by
  obtain ⟨a,ha,ma,sa⟩ := shorten_inside_neighborhood e isOpen_interior near
  obtain ⟨b,hb,mb,sb⟩ := shorten_inside_neighborhood v isOpen_interior far
  let T : TrackedMaterialPath f a.source b.source a.outer.image b.outer.image δ := {
    P with
    at_first := fun t x hx => P.at_first t x (interior_subset (sa hx))
    at_last := fun t x hx => P.at_last t x (interior_subset (sb hx))
    gap := by rw [ha,hb]; exact P.gap }
  obtain ⟨Γ,slices⟩ := T.fixed_scale a b p q start finish hδ
  refine ⟨Γ,fun t => ?_⟩
  obtain ⟨A,B,ea,eb,gap⟩ := slices t
  exact ⟨A,B,fun n => ea ▸ ma n,fun n => eb ▸ mb n,gap⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
