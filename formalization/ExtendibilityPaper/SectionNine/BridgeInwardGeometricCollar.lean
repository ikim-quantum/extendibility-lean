import ExtendibilityPaper.SectionNine.BridgeInwardBallDistance
import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar

/-! A material half-collar at a standard end is embedded onto the full
distance shell of the filled disk. The disk requires only its given
inward collar at scale R. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}
  (p : Point b R) (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
  (jo : IsOpen (range j)) (face : range (p.f.boundaryMap ∘ j)=frontier F.image)
  (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n)-s • p.normal.map (j n)∈F.image)
  {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R)

include jo face inward v in
private theorem matched_inward_foot {x k : RoundBall.Boundary d}
    (eq : F.boundaryMap x=p.f.boundaryMap (j k)) : ν.map x=p.normal.map (j k) := by
  obtain ⟨s,hs,n,tube,same⟩ := BridgeFrame.small_outward_reference F v p.positive
  exact (same x).symm.trans (BridgeFrame.matched_outer_normal F j jo face p.normal inward n hs tube x k eq)

include jo face inward v in
/-- The full material half-collar is embedded, with no exterior radius supplied. -/
theorem embedded_halfCollar_of_inward (emb : Injective (p.f.boundaryMap ∘ j)) :
    InjOn p.f.map (halfCollar p (range j)) := by
  rintro _ ⟨⟨_,w⟩,⟨⟨k,rfl⟩,hw⟩,rfl⟩ _ ⟨⟨_,z⟩,⟨⟨l,rfl⟩,hz⟩,rfl⟩ he
  let t := ImmersedRegion.collarParameter (j k,w)
  let s := ImmersedRegion.collarParameter (j l,z)
  have vt : 0≤t := ImmersedRegion.collarParameter_nonneg _
  have vs : 0≤s := ImmersedRegion.collarParameter_nonneg _
  change t<R/2 at hw
  change s<R/2 at hz
  have ht := hw.trans (half_lt_self p.positive)
  have hs := hz.trans (half_lt_self p.positive)
  rw [p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact ht),
      p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact hs)] at he
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  obtain ⟨x,hx⟩ := feet.symm ▸ mem_range_self (f:=p.f.boundaryMap ∘ j) k
  obtain ⟨y,hy⟩ := feet.symm ▸ mem_range_self (f:=p.f.boundaryMap ∘ j) l
  change F.boundaryMap x=p.f.boundaryMap (j k) at hx
  change F.boundaryMap y=p.f.boundaryMap (j l) at hy
  have hn := matched_inward_foot p F j jo face inward v hx
  have hm := matched_inward_foot p F j jo face inward v hy
  have eq := BridgeFrame.inward_normal_injective F v (x₁:=(x,t)) (x₂:=(y,s))
    ⟨trivial,vt,ht⟩ ⟨trivial,vs,hs⟩ (by
      change F.boundaryMap x-t • ν.map x=F.boundaryMap y-s • ν.map y
      rwa [hx,hy,hn,hm])
  have kl : k=l := emb (hx.symm.trans ((congrArg F.boundaryMap (congrArg Prod.fst eq)).trans hy))
  have wz : w=z := by
    have ts : t=s := congrArg Prod.snd eq
    change w.val 0=z.val 0 at ts
    apply Subtype.ext
    ext i
    simpa [show i=0 from Subsingleton.elim _ _] using ts
  rw [kl,wz]

include jo face inward v in
/-- The material half-collar covers every site of the physical inner shell. -/
theorem physical_image_halfCollar_of_inward :
    p.f.map '' halfCollar p (range j)=F.image ∩ {y | infDist y (frontier F.image)<R/2} := by
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  ext y
  constructor
  · rintro ⟨_,⟨⟨_,w⟩,⟨⟨k,rfl⟩,hw⟩,rfl⟩,rfl⟩
    let t := ImmersedRegion.collarParameter (j k,w)
    have h0 : 0≤t := ImmersedRegion.collarParameter_nonneg _
    change t<R/2 at hw
    have ht := hw.trans (half_lt_self p.positive)
    obtain ⟨x,hx⟩ := feet.symm ▸ mem_range_self (f:=p.f.boundaryMap ∘ j) k
    change F.boundaryMap x=p.f.boundaryMap (j k) at hx
    have hn := matched_inward_foot p F j jo face inward v hx
    have ⟨inside,depth⟩ := BridgeFrame.inward_normal_depth F v p.positive x h0 ht
    rw [p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact ht)]
    change p.f.boundaryMap (j k)-t • p.normal.map (j k)∈_
    rw [←hx,←hn]
    exact ⟨inside,depth.trans_lt hw⟩
  · rintro ⟨hy,hnear⟩
    let t := infDist y (frontier F.image)
    have ht : 0≤t := infDist_nonneg
    change t<R/2 at hnear
    obtain ⟨x,eq⟩ := BridgeFrame.inward_nearest_exists F v p.positive hy
    obtain ⟨k,hk⟩ := feet ▸ mem_range_self (f:=F.boundaryMap) x
    change p.f.boundaryMap (j k)=F.boundaryMap x at hk
    have hn := matched_inward_foot p F j jo face inward v hk.symm
    refine ⟨_,mem_materialBand (mem_range_self k) ht hnear,?_⟩
    let z : N × EuclideanHalfSpace 1 := (j k,inwardHalf t)
    have depth : ImmersedRegion.collarParameter z=t := max_eq_right ht
    rw [p.collar.normal_formula z (by rw [p.collar.source_eq]; exact depth.trans_lt (hnear.trans (half_lt_self p.positive))),depth]
    change p.f.boundaryMap (j k)-t • p.normal.map (j k)=y
    rwa [hk,←hn]

end ExtendibilityPaper.SectionNine.GeometricCollar
#print axioms ExtendibilityPaper.SectionNine.GeometricCollar.embedded_halfCollar_of_inward
#print axioms ExtendibilityPaper.SectionNine.GeometricCollar.physical_image_halfCollar_of_inward
