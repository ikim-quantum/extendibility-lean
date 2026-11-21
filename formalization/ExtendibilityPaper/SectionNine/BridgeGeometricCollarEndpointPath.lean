import ExtendibilityPaper.SectionNine.BridgeGeometricCollarPath
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarCutoff

/-! One readout path simultaneously realizes all four endpoint registers
of the half-open collar prescription on the given host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ a : ℝ}

private def endpointTime : Bool → unitInterval
  | false => 0
  | true => 1

theorem readout_realizing_endpoint_registers
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (tube : ∀ i t, InjOn (normalTube (F i t).toImmersedRegion (ν i t)) (univ ×ˢ Ioo (-R) R))
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (H : AmbientSpinSystem (Ambient d)) (ha : 0≤a) (haR : a<R) :
    ∃ Γ : C(unitInterval,TameReadout b (R/8) δ),
      (∀ t, (Γ t).val.1=(p t).restrictScale (by linarith [(p t).positive]) (by linarith [(p t).positive])) ∧
      ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
        let s := TameStateFamily.workingSource H (p t) a ha haR
        let C := original b a '' range ((Γ t).val.2.2 i)
        C ⊆ occurrence (p t) a (range (j i)) ∧ s.regionSites C=s.regionSites (occurrence (p t) a (range (j i))) := by
  obtain ⟨w,hw,sites⟩ := common_closed_endpoint_registers H ha haR (p ∘ endpointTime)
    (fun _ i => range (j i)) (lo:=R/4) (by linarith [(p 0).positive])
  obtain ⟨Γ,host,marks⟩ := geometric_readout_path p hs j sj rj jo di F ν tube emb face inward gap hw.1.le hw.2
  refine ⟨Γ,fun t => Point.eq_of_map_eq _ _ (fun x => congrArg (fun f => ImmersedRegion.map f x) (host t)),?_⟩
  intro t ht i
  dsimp only
  rw [marks]
  constructor
  · apply image_mono
    rw [ProtectedInnerCollar.region_eq_chart_image]
    exact image_mono (fun z hz => ⟨hz.1,hz.2.trans_lt hw.2⟩)
  · rcases ht with h | h
    · subst t; exact sites false i
    · have e : t=1 := h
      subst t; exact sites true i

end ExtendibilityPaper.SectionNine.GeometricCollar
