import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar
import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch

/-! The marked half-collar of a standard outer boundary is genuinely
embedded. Its physical image is the full half-open distance shell of the
given filling. The interior of the bridge may cover the same points again. -/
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
  (nF : F.toImmersedRegion.UnitNormal)
  (tube : InjOn (normalTube F.toImmersedRegion nF) (univ ×ˢ Ioo (-R) R))

include jo face inward tube in
private theorem match_point (k : RoundBall.Boundary d) :
    ∃ x, F.boundaryMap x=p.f.boundaryMap (j k) ∧
      (F.outwardNormal nF p.positive tube).map x=p.normal.map (j k) := by
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  obtain ⟨x,hx⟩ := feet.symm ▸ (mem_range_self (f:=p.f.boundaryMap ∘ j) k)
  exact ⟨x,hx,BridgeFrame.matched_outer_normal F j jo face p.normal inward nF p.positive tube x k hx⟩

include jo face inward tube in
theorem signed_rays_injective (emb : Injective (p.f.boundaryMap ∘ j)) :
    InjOn (fun z : RoundBall.Boundary d × ℝ => p.f.boundaryMap (j z.1)+z.2 • p.normal.map (j z.1))
      (univ ×ˢ Ioo (-R) R) := by
  rintro ⟨k,t⟩ hk ⟨l,s⟩ hl he
  obtain ⟨x,hx,hn⟩ := match_point p F j jo face inward nF tube k
  obtain ⟨y,hy,hm⟩ := match_point p F j jo face inward nF tube l
  have hh : normalTube F.toImmersedRegion (F.outwardNormal nF p.positive tube) (x,t)=
      normalTube F.toImmersedRegion (F.outwardNormal nF p.positive tube) (y,s) := by
    change F.boundaryMap x+t • _=F.boundaryMap y+s • _
    simpa only [hx,hy,hn,hm] using! he
  have eq := F.outwardNormal_normalTube_injOn nF p.positive tube
    (x₁:=(x,t)) (x₂:=(y,s)) ⟨trivial,hk.2⟩ ⟨trivial,hl.2⟩ hh
  have ht : t=s := congrArg (fun z : RoundBall.Boundary d × ℝ => z.2) eq
  exact Prod.ext (emb (hx.symm.trans ((congrArg F.boundaryMap (congrArg Prod.fst eq)).trans hy)))
    ht

include jo face inward tube in
theorem embedded_halfCollar (emb : Injective (p.f.boundaryMap ∘ j)) :
    InjOn p.f.map (halfCollar p (range j)) := by
  rintro _ ⟨⟨_,v⟩,⟨⟨k,rfl⟩,hv⟩,rfl⟩ _ ⟨⟨_,w⟩,⟨⟨l,rfl⟩,hw⟩,rfl⟩ he
  let t := ImmersedRegion.collarParameter (j k,v)
  let s := ImmersedRegion.collarParameter (j l,w)
  have hR := p.positive
  have vt : 0≤t := ImmersedRegion.collarParameter_nonneg _
  have ws : 0≤s := ImmersedRegion.collarParameter_nonneg _
  change t<R/2 at hv
  change s<R/2 at hw
  rw [p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact hv.trans (half_lt_self hR)),
      p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact hw.trans (half_lt_self hR))] at he
  have eq := signed_rays_injective p F j jo face inward nF tube emb (x₁:=(k,-t)) (x₂:=(l,-s))
    ⟨trivial,by constructor <;> linarith⟩ ⟨trivial,by constructor <;> linarith⟩
    (by simpa only [t,s,neg_smul,sub_eq_add_neg] using! he)
  have kl := congrArg Prod.fst eq
  have vw : v=w := by
    have ts : -t= -s := congrArg Prod.snd eq
    change -(v.val 0)= -(w.val 0) at ts
    apply Subtype.ext
    ext i
    have h : i=0 := Subsingleton.elim _ _
    simpa [h] using neg_injective ts
  rw [show k=l from kl,vw]

include jo face inward tube in
theorem physical_image_halfCollar :
    p.f.map '' halfCollar p (range j)=F.image ∩ {y | infDist y (frontier F.image)<R/2} := by
  let ν := F.outwardNormal nF p.positive tube
  have reach := F.outwardNormal_normalTube_injOn nF p.positive tube
  have hR := p.positive
  ext y
  constructor
  · rintro ⟨_,⟨⟨_,w⟩,⟨⟨k,rfl⟩,hw⟩,rfl⟩,rfl⟩
    let t := ImmersedRegion.collarParameter (j k,w)
    have h0 : 0≤t := ImmersedRegion.collarParameter_nonneg _
    change t<R/2 at hw
    have small : |-t|<R := by rw [abs_neg,abs_of_nonneg h0]; linarith
    obtain ⟨x,hx,hn⟩ := match_point p F j jo face inward nF tube k
    have eq : p.f.map (p.collar.chart (j k,w))=F.normalRay ν x (-t) := by
      rw [p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact hw.trans (half_lt_self hR))]
      change _=F.boundaryMap x+(-t) • ν.map x
      rw [hx,show ν.map x=_ from hn,neg_smul,sub_eq_add_neg]
    rw [eq]
    refine ⟨(F.outwardNormal_mem_image_iff nF hR tube x small).mpr (neg_nonpos.mpr h0),?_⟩
    have hh := F.toImmersedRegion.normalTube_infDist ν reach x (-t) small
    change infDist (F.normalRay ν x (-t)) (range F.boundaryMap)=|-t| at hh
    change infDist (F.normalRay ν x (-t)) (frontier F.image)<R/2
    rw [←F.boundaryMap_range_eq_frontier,hh,abs_neg,abs_of_nonneg h0]
    exact hw
  · rintro ⟨hy,hnear⟩
    change infDist y (frontier F.image)<R/2 at hnear
    have ne : (range F.boundaryMap).Nonempty := ⟨_,mem_range_self (RoundBall.boundaryBasepoint d)⟩
    have near : y∈thickening R (range F.boundaryMap) := (mem_thickening_iff_infDist_lt ne).mpr
      (F.boundaryMap_range_eq_frontier.symm ▸ hnear.trans (half_lt_self hR))
    obtain ⟨⟨x,t⟩,⟨⟨_,ht⟩,eq⟩,_⟩ := F.toImmersedRegion.existsUnique_normalTube_coordinates ν reach y near
    change F.normalRay ν x t=y at eq
    have ts := (F.outwardNormal_mem_image_iff nF hR tube x (abs_lt.mpr ht)).mp (eq.symm ▸ hy)
    have td := F.toImmersedRegion.normalTube_infDist ν reach x t (abs_lt.mpr ht)
    change infDist (F.normalRay ν x t) (range F.boundaryMap)=|t| at td
    rw [eq,F.boundaryMap_range_eq_frontier,abs_of_nonpos ts] at td
    have feet := F.boundaryMap_range_eq_frontier.trans face.symm
    obtain ⟨k,hk⟩ := feet ▸ (mem_range_self (f:=F.boundaryMap) x)
    have hn := BridgeFrame.matched_outer_normal F j jo face p.normal inward nF hR tube x k hk.symm
    have ht' : -t<R/2 := td ▸ hnear
    refine ⟨_,mem_materialBand (mem_range_self k) (neg_nonneg.mpr ts) ht',?_⟩
    let z : N × EuclideanHalfSpace 1 := (j k,inwardHalf (-t))
    have depth : ImmersedRegion.collarParameter z= -t := max_eq_right (neg_nonneg.mpr ts)
    rw [p.collar.normal_formula z (by rw [p.collar.source_eq]; exact depth.trans_lt (ht'.trans (half_lt_self hR))),depth]
    change p.f.boundaryMap (j k)-(-t) • p.normal.map (j k)=y
    change p.f.boundaryMap (j k)=F.boundaryMap x at hk
    simpa only [hk,show p.normal.map (j k)=ν.map x from hn.symm,neg_smul,sub_neg_eq_add] using! eq

end ExtendibilityPaper.SectionNine.GeometricCollar
