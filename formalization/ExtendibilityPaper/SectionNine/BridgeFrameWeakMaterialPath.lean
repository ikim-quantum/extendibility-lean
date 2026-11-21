import ExtendibilityPaper.SectionNine.BridgeFrameJoinedReadout
import ExtendibilityPaper.SectionNine.BridgeFrameReadoutEndpointScale
import ExtendibilityPaper.SectionNine.BridgeFrameTameReadoutScale

/-! A weak outer-boundary deformation gives a fixed-scale material path
between the complete original annular readouts on the actual host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] {f : ImmersedRegion d M N}

theorem tame_material_path_of_weak_deformation (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (ji : ∀ i, Injective (j i))
    (dj : Disjoint (range (j false)) (range (j true)))
    {v : f.UnitNormal} {R : ℝ} (c : f.InnerNormalCollar v R) (hR : 0<R)
    (g : unitInterval → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2))
    (hi : ∀ i t, Injective ((g t).boundaryMap ∘ j i))
    (a : (e : Bool) → Bool → MarkedAnnularEnd (g (readoutEndpoint e))) (T : Bool → Set M) (closed : ∀ e, IsClosed (T e))
    (apart : ∀ e i, Disjoint (a e i).source (a e (!i)).source)
    (cover : ∀ e i x, x∈(a e i).source ∨ x∈(a e (!i)).source ∨ x∈T e)
    (seam : ∀ e i x, x∈(a e i).source ∩ T e → ∃ n, x=(a e i).mark (n,0))
    (edge : ∀ e i, range ((g (readoutEndpoint e)).boundary.inclusion ∘ j i)=range (fun n => (a e i).mark (n,1)))
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ t n m, δ≤dist ((g t).boundaryMap (j false n)) ((g t).boundaryMap (j true m)))
    (endGap : ∀ e x, x∈(a e false).outer.image → ∀ y∈(a e true).outer.image, δ≤dist x y)
    {Q : ℝ} (hQ : 0<Q) (H : Bool → TameParameterSpace.Point f.boundary Q)
    (hH : ∀ e, (H e).f=g (readoutEndpoint e))
    (original : ∀ e i, TameParameterSpace.Point (a e i).annulus.boundary Q)
    (hOrig : ∀ e i, (original e i).f=(a e i).annulus)
    (fullTube : ∀ e i, InjOn (WorkingCollar.normalTube (original e i).f (original e i).normal) (univ ×ˢ Ioo (-Q) Q)) :
    ∃ (E : Bool → Bool → Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞)
      (γ : C(unitInterval,TameReadout f.boundary Q (δ/2))),
      (∀ e, (γ (readoutEndpoint e)).val.1=H e) ∧
      (∀ e i z, (γ (readoutEndpoint e)).val.2.2 i z=(a e i).mark (E e i z)) ∧
      ∀ e i z, ((γ (readoutEndpoint e)).val.2.1 i).f.map z=(a e i).annulus.map (E e i z) := by
  obtain ⟨A,B,E,start,join,_⟩ := readout_phases_of_weak_deformation j sj rj jo ji dj c hR g hb hs hi
    a T closed apart cover seam edge hδ gap endGap
  obtain ⟨ρ,hρ,γ,host,mark,_⟩ := join_tame_readout_phases c hR g hb hs A B join
  have marks (e i : Bool) (z : RoundAnnulus.Source d) :
      (γ (readoutEndpoint e)).val.2.2 i z=(a e i).mark (E e i z) := (mark e i z).trans (start e i z)
  have maps (e i : Bool) (z : RoundAnnulus.Source d) :
      ((γ (readoutEndpoint e)).val.2.1 i).f.map z=(a e i).annulus.map (E e i z) := by
    rw [←(γ (readoutEndpoint e)).property.2.2.1,host,marks]; exact (a e i).physical _
  have hm (e : Bool) (x : M) : (γ (readoutEndpoint e)).val.1.f.map x=(H e).f.map x := by rw [host,hH]
  choose P Ph Pm Pj using fun e => endpoint_readout_at_scale (γ (readoutEndpoint e)) (H e) (hm e)
    (fun i => (a e i).annulus) (original e) (hOrig e) (fullTube e) (E e) (maps e)
  have eqm (e i : Bool) (x : RoundAnnulus.Source d) :
      (γ (readoutEndpoint e)).val.2.2 i x=(P e).val.2.2 i x := by rw [Pj]
  obtain ⟨Γ⟩ := amplify_readout_path hρ hQ (P false) (P true) γ
    (fun x => (hm false x).trans (by rw [Ph])) (fun x => (hm true x).trans (by rw [Ph]))
    (eqm false) (eqm true)
  have ep (e : Bool) : Γ (readoutEndpoint e)=P e := by cases e; exact Γ.source; exact Γ.target
  exact ⟨E,Γ.toContinuousMap,fun e => (congrArg (fun k : TameReadout f.boundary Q (δ/2) => k.val.1) (ep e)).trans (Ph e),
    fun e i z => (congrArg (fun k : TameReadout f.boundary Q (δ/2) => k.val.2.2 i z) (ep e)).trans ((eqm e i z).symm.trans (marks e i z)),
    fun e i z => (congrArg (fun k : TameReadout f.boundary Q (δ/2) => (k.val.2.1 i).f.map z) (ep e)).trans (Pm e i z)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.tame_material_path_of_weak_deformation
