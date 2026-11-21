import ExtendibilityPaper.SectionNine.HairpinRawMaterialCharts
import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! # The geometric half-collars keep their designated material rings

An inward material normal ray and the inverse on the broad annulus are
two lifts of the same physical segment. They agree at the labeled
sphere. Uniqueness of lifts keeps them on the same ring for the whole
segment, independently of the choice of the tame point's collar chart. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open TameParameterSpace WorkingCollar GeometricCollar
variable {d : ℕ} (S : BridgeShape d)
variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
  {b : SmoothBoundary (d+2) X N} {R : ℝ} (p : Point b R)

/-- One width serves both entire labeled collars, before any physical
dilation or entropy argument. -/
theorem place_halfCollars_in_rings (localShape : IsLocallyInjective S.shapeMap)
    (f : X → S.Material) (cf : Continuous f) (pos : ∀ x, S.shapeMap (f x)=p.f.map x)
    (ends : Bool → Set N) (label : ∀ i, ∀ n∈ends i, ∃ r : NarrowRingPoints d,
      r.val.1=i ∧ f (b.inclusion n)=S.ringPoint r.val) :
    ∃ (w : ℝ) (hw : 0<w) (leR : w≤R), ∀ i, ∀ x∈halfCollar (p.restrictScale hw leR) (ends i),
      ∃ y : RoundAnnulus.Source (d+2), f x=S.ringPoint (i,y) := by
  obtain ⟨η,hη,ringBuffer⟩ := S.exists_ring_buffer
  let w := min R η
  have hw : 0<w := lt_min p.positive hη
  have leR : w≤R := min_le_left _ _
  let g := p.restrictScale hw leR
  let T := w/2
  have tpos : 0<T := half_pos hw
  have less : T<w := half_lt_self hw
  have bound : T≤η := less.le.trans (min_le_right _ _)
  refine ⟨w,hw,leR,?_⟩
  rintro i x ⟨q,⟨hn,depth⟩,rfl⟩
  obtain ⟨r,tag,initial⟩ := label i q.1 hn
  let line (t : Icc (0:ℝ) T) := g.inwardStrip T (q.1,t)
  have cl : Continuous line := (g.continuous_inwardStrip less).comp (continuous_const.prodMk continuous_id)
  let time0 : Icc (0:ℝ) T := ⟨0,le_rfl,tpos.le⟩
  have zero : line time0=b.inclusion q.1 := g.inwardStrip_zero tpos.le q.1
  have base : p.f.map (b.inclusion q.1)=S.ringMap r.val := (pos _).symm.trans (congrArg S.shapeMap initial)
  have disk (t : Icc (0:ℝ) T) : p.f.map (line t)∈closedBall (S.ringMap r.val) η := by
    change g.f.map (g.inwardStrip T (q.1,t))∈_
    rw [g.map_inwardStrip less]
    change dist (p.f.map (b.inclusion q.1)-t.val • g.normal.map q.1) (S.ringMap r.val)≤η
    rw [base,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,g.normal.norm_one,Real.norm_eq_abs,abs_of_nonneg t.property.1,mul_one]
    exact t.property.2.trans bound
  have inRing (t : Icc (0:ℝ) T) : ∃ y : RoundAnnulus.Source (d+2), S.ringMap (r.val.1,y)=p.f.map (line t) :=
    ringBuffer r.val.1 r.val.2 r.property (disk t)
  let ringArg (t : Icc (0:ℝ) T) : range S.ringMap :=
    ⟨p.f.map (line t),let ⟨z,hz⟩ := inRing t; ⟨(r.val.1,z),hz⟩⟩
  have ca : Continuous ringArg := (p.f.map.contMDiff.continuous.comp cl).subtype_mk _
  have inv0 : S.ringCoordinate (ringArg time0)=r.val := S.ringMap_injective
    ((S.ringCoordinate_apply _).trans (by change p.f.map (line time0)=_; rw [zero,base]))
  let : PreconnectedSpace (Icc (0:ℝ) T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have liftEq : f ∘ line=S.ringLift ∘ ringArg :=
    (T2Space.isSeparatedMap S.shapeMap).eq_of_comp_eq localShape (cf.comp cl) (S.continuous_ringLift.comp ca)
      (funext (fun t => (pos _).trans (S.shapeMap_ringLift (ringArg t)).symm)) time0
      (by change f (line time0)=S.ringPoint (S.ringCoordinate (ringArg time0)); rw [inv0,zero,initial])
  let t : Icc (0:ℝ) T := ⟨ImmersedRegion.collarParameter q,ImmersedRegion.collarParameter_nonneg q,depth.le⟩
  obtain ⟨y,hy⟩ := inRing t
  have inv := S.ringMap_injective ((S.ringCoordinate_apply (ringArg t)).trans hy.symm)
  refine ⟨y,?_⟩
  have eq := congrFun liftEq t
  change f (g.collar.chart (q.1,inwardHalf (q.2.val 0)))=S.ringPoint (S.ringCoordinate (ringArg t)) at eq
  rwa [inwardHalf_of_half,inv,tag] at eq
end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.place_halfCollars_in_rings
