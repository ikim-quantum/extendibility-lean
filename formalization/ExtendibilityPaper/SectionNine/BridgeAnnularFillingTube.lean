import ExtendibilityPaper.SectionNine.BridgeInwardBallDistance
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialRoundify

/-! A full face of an embedded tame annulus supplies the signed tube of
its filling, including on the exterior of the filled disk. The physical
boundary parametrizations and normal orientations may differ. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {R : ℝ}

theorem filling_tube_of_boundary_subset [CompactSpace N] (f : ImmersedRegion d M N)
    (ν : f.UnitNormal) (tube : InjOn (normalTube f ν) (univ ×ˢ Ioo (-R) R))
    (F : SmoothDiskEmbedding d) (tame : F.toImmersedRegion.IsTame R)
    (covered : range F.boundaryMap ⊆ range f.boundaryMap) : F.IsTameBoundary R := by
  obtain ⟨hR,μ,curv,_⟩ := tame
  refine ⟨hR,μ,curv,?_⟩
  have coords (x : RoundBall.Boundary d) (t : ℝ) :
      ∃ (n : N) (u : ℝ), f.boundaryMap n=F.boundaryMap x ∧ |u|=|t| ∧
      normalTube f ν (n,u)=normalTube F.toImmersedRegion μ (x,t) := by
    obtain ⟨n,hn⟩ := covered (mem_range_self x)
    let b := R/2
    have hb : 0<b := half_pos hR
    let z := normalTube f ν (n,b)
    have near := f.normalTube_isNearest ν tube n b ((abs_of_pos hb).trans_lt (half_lt_self hR))
    have nearF : NormalTube.IsNearest F.toImmersedRegion.boundaryMap z x := by
      intro y
      obtain ⟨k,hk⟩ := covered (mem_range_self y)
      change dist z (F.boundaryMap x) ≤ dist z (F.boundaryMap y)
      rw [←hn,←hk]
      exact near k
    obtain ⟨v,eq⟩ := F.toImmersedRegion.normal_representation_of_isNearest μ z x nearF
    have hv : |v|=b := by
      calc |v| = dist z (F.boundaryMap x) := by rw [eq]; exact (F.toImmersedRegion.normalTube_dist μ x v).symm
           _ = b := by rw [←hn]; exact (f.normalTube_dist ν n b).trans (abs_of_pos hb)
    have scale : b • ν.map n = v • μ.map x := by
      change f.boundaryMap n + b • ν.map n=F.boundaryMap x + v • μ.map x at eq
      rw [hn] at eq
      exact add_left_cancel eq
    rcases abs_choice v with same|flip
    · have ev : v=b := same ▸ hv
      rw [ev] at scale
      have normals := smul_right_injective (Ambient d) hb.ne' scale
      exact ⟨n,t,hn,rfl,show f.boundaryMap n + t • ν.map n = F.boundaryMap x + t • μ.map x by rw [hn,normals]⟩
    · have ev : v= -b := by rw [flip] at hv; linarith
      rw [ev,neg_smul,←smul_neg] at scale
      have normals := smul_right_injective (Ambient d) hb.ne' scale
      exact ⟨n,-t,hn,abs_neg _,show f.boundaryMap n + (-t) • ν.map n = F.boundaryMap x + t • μ.map x by rw [hn,normals,neg_smul,smul_neg,neg_neg]⟩
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ eq
  obtain ⟨n,u,hn,hu,eu⟩ := coords x t
  obtain ⟨k,v,hk,hv,ev⟩ := coords y s
  have h := tube (x₁:=(n,u)) (x₂:=(k,v)) ⟨trivial,abs_lt.mp (hu.trans_lt (abs_lt.mpr ht))⟩
    ⟨trivial,abs_lt.mp (hv.trans_lt (abs_lt.mpr hs))⟩ (eu.trans (eq.trans ev.symm))
  have xy := F.boundaryMap_injective (hn.symm.trans ((congrArg f.boundaryMap (congrArg Prod.fst h)).trans hk))
  subst y
  change F.boundaryMap x+t • μ.map x=F.boundaryMap x+s • μ.map x at eq
  have hnz : μ.map x ≠ 0 := fun h => by simpa [h] using μ.norm_one x
  exact Prod.ext rfl ((smul_left_injective ℝ hnz) (add_left_cancel eq))

theorem MarkedAnnularEnd.filling_tube {f : ImmersedRegion d M N} (e : MarkedAnnularEnd f)
    (tame : e.outer.toImmersedRegion.IsTame R) (ν : e.annulus.UnitNormal)
    (tube : InjOn (normalTube e.annulus ν) (univ ×ˢ Ioo (-R) R)) : e.outer.IsTameBoundary R := by
  apply filling_tube_of_boundary_subset e.annulus ν tube _ tame
  rw [e.outer_face]
  rintro _ ⟨n,rfl⟩
  have boundary : (n,(1 : unitInterval)) ∈ range e.annulus.boundary.inclusion := by
    rw [e.annulus.boundary.range_eq,←(RoundAnnulus.boundary d).range_eq]
    exact ⟨Sum.inr n,rfl⟩
  obtain ⟨k,hk⟩ := boundary
  exact ⟨k,congrArg e.annulus.map hk⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.MarkedAnnularEnd.filling_tube
