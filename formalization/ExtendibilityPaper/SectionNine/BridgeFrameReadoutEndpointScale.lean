import ExtendibilityPaper.SectionNine.BridgeFrameTameReadout
import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryRelabel

/-! Recover the original prescribed macroscopic endpoint scale after a
smooth relabeling of each entire original annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {b : SmoothBoundary d M N}
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] {b' : SmoothBoundary d M' N'}

theorem relabeled_tube {Q : ℝ} (e : SmoothBoundaryReparametrization b' b) (p : Point b Q)
    (tube : InjOn (WorkingCollar.normalTube p.f p.normal) (univ ×ˢ Ioo (-Q) Q)) :
    InjOn (WorkingCollar.normalTube (e.point p).f (e.point p).normal) (univ ×ˢ Ioo (-Q) Q) := by
  have commute (n : N') : (e.point p).f.boundaryMap n=p.f.boundaryMap (e.boundary n) := by
    change p.f.map (e.source (b'.inclusion n))=p.f.map (p.f.boundary.inclusion (e.boundary n))
    rw [e.commute,p.boundary_eq]
  rintro ⟨n,s⟩ ⟨_,hs⟩ ⟨m,t⟩ ⟨_,ht⟩ eq
  change (e.point p).f.boundaryMap n+s • (e.point p).normal.map n=(e.point p).f.boundaryMap m+t • (e.point p).normal.map m at eq
  rw [commute,commute,e.point_normal,e.point_normal] at eq
  have h : (e.boundary n,s)=(e.boundary m,t) := tube ⟨mem_univ _,hs⟩ ⟨mem_univ _,ht⟩ eq
  exact Prod.ext (e.boundary.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The original readouts are required to have their prescribed full
two-sided reach and inward collars at Q. -/
theorem endpoint_readout_at_scale {ρ Q δ : ℝ} (p : TameReadout b ρ δ) (host : Point b Q)
    (hostEq : ∀ x, p.val.1.f.map x=host.f.map x)
    (F : Bool → ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (A : ∀ i, Point (F i).boundary Q) (orig : ∀ i, (A i).f=F i)
    (tube : ∀ i, InjOn (WorkingCollar.normalTube (A i).f (A i).normal) (univ ×ˢ Ioo (-Q) Q))
    (E : Bool → Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞)
    (maps : ∀ i x, (p.val.2.1 i).f.map x=(F i).map (E i x)) :
    ∃ q : TameReadout b Q δ, q.val.1=host ∧ (∀ i x, (q.val.2.1 i).f.map x=(F i).map (E i x)) ∧
      q.val.2.2=p.val.2.2 := by
  let P (i : Bool) := p.val.2.1 i
  have phys (i : Bool) (x : RoundAnnulus.Source d) : (P i).f.map x=(A i).f.map (E i x) := by rw [orig]; exact maps i x
  have he (i : Bool) : ∃ D : SmoothBoundaryReparametrization (RoundAnnulus.boundary d) (F i).boundary, D.source=E i := by
    have h := reparametrize_boundary_of_source (A i).f (P i).f (A i).normal (P i).normal (E i) (phys i)
    rwa [(P i).boundary_eq,(A i).boundary_eq] at h
  choose D eD using he
  let B (i : Bool) := (D i).point (A i)
  have eqB (i : Bool) (x : RoundAnnulus.Source d) : (B i).f.map x=(P i).f.map x := by
    change (A i).f.map ((D i).source x)=_
    rw [eD]; exact (phys i x).symm
  refine ⟨⟨(host,B,p.val.2.2),fun i x y xy => (p.property.1 i) ((eqB i x).symm.trans (xy.trans (eqB i y))),
    fun i => relabeled_tube (D i) (A i) (tube i),fun i x => ?_,p.property.2.2.2.1,fun x y => ?_⟩,
    rfl,fun i x => (eqB i x).trans (maps i x),rfl⟩
  · change host.f.map (p.val.2.2 i x)=(B i).f.map x
    rw [←hostEq,eqB]; exact p.property.2.2.1 i x
  · change δ≤dist ((B false).f.map x) ((B true).f.map y)
    rw [eqB,eqB]; exact p.property.2.2.2.2 x y

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.endpoint_readout_at_scale
