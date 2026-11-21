import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch
import ExtendibilityPaper.Geometry.SmoothDiskNormalCollar
import ExtendibilityPaper.Geometry.OutwardNormalFamilyCollar

/-! Exact inward distances for a tame filled disk. Only its material
inward collar has to exist at the specified radius. A short auxiliary
two-sided tube identifies the sign of a nearest normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) {R : ℝ}
    {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R) (hR : 0<R)

include v hR in
theorem small_outward_reference :
    ∃ (s : ℝ) (pos : 0<s) (n : F.toImmersedRegion.UnitNormal)
      (tube : InjOn (normalTube F.toImmersedRegion n) (univ ×ˢ Ioo (-s) s)),
      ∀ x, (F.outwardNormal n pos tube).map x=ν.map x := by
  obtain ⟨s,hs,h⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F)
    (F.map.contMDiff.comp contMDiff_snd)
  obtain ⟨_,n,curv,tube⟩ := h 0
  let w := F.normalCollar n hs curv tube
  exact ⟨s,hs,n,tube, fun x =>
    (v.normal_eq_referenceFormula hR rfl w hs x).trans (v.normal_eq_referenceFormula hR rfl v hR x).symm⟩

include v hR in
/-- Every nearest point of an interior or boundary point of the disk is
on an inward normal, at its actual distance from the full boundary. -/
theorem inward_nearest_exists {y : Ambient d} (hy : y∈F.image) :
    ∃ x : RoundBall.Boundary d,
      F.boundaryMap x - infDist y (frontier F.image) • ν.map x=y := by
  obtain ⟨s,hs,n,tube,same⟩ := small_outward_reference F v hR
  have nonempty : (range F.boundaryMap).Nonempty := ⟨_,mem_range_self (RoundBall.boundaryBasepoint d)⟩
  obtain ⟨_,⟨x,rfl⟩,hd⟩ := F.isCompact_boundary.exists_infDist_eq_dist nonempty y
  rw [F.boundaryMap_range_eq_frontier] at hd
  have nearest : NormalTube.IsNearest F.toImmersedRegion.boundaryMap y x := by
    intro z
    change dist y (F.boundaryMap x) ≤ dist y (F.boundaryMap z)
    rw [←hd]
    exact infDist_le_dist_of_mem (F.boundaryMap_range_eq_frontier ▸ mem_range_self z)
  obtain ⟨t,raw⟩ := F.toImmersedRegion.normal_representation_of_isNearest ν y x nearest
  change y=F.boundaryMap x+t • ν.map x at raw
  have len : |t|=infDist y (frontier F.image) := by
    rw [hd,raw]
    exact (F.toImmersedRegion.normalTube_dist ν x t).symm
  have nonpos : t ≤ 0 := by
    by_contra! pos
    let u := min (s/2) (t/2)
    have up : 0<u := lt_min (half_pos hs) (half_pos pos)
    have us : u<s := (min_le_left ..).trans_lt (half_lt_self hs)
    have ut : u<t := (min_le_right ..).trans_lt (half_lt_self pos)
    let z := F.boundaryMap x + u • ν.map x
    have out : z∉F.image := by
      have h := F.outwardNormal_positive_notMem n hs tube x ⟨up,us⟩
      change F.boundaryMap x+u • (F.outwardNormal n hs tube).map x∉F.image at h
      rwa [same] at h
    let B := ball y (infDist y (frontier F.image))
    have positive : 0 < infDist y (frontier F.image) := len ▸ abs_pos.mpr pos.ne'
    have cover : B ⊆ interior F.image ∪ F.imageᶜ := by
      intro z hz
      by_cases hi : z∈F.image
      · left
        by_contra notin
        have bf : z∈frontier F.image := ⟨subset_closure hi,notin⟩
        have lower : infDist y (frontier F.image) ≤ dist y z := infDist_le_dist_of_mem bf
        have upper : dist z y < infDist y (frontier F.image) := mem_ball.mp hz
        rw [dist_comm] at upper
        exact (not_lt_of_ge lower) upper
      · exact Or.inr hi
    have inside := isPreconnected_ball.subset_or_subset isOpen_interior F.isClosed_image.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) cover
    have hit : z ∈ B := by
      change dist (F.boundaryMap x + u • ν.map x) y < _
      rw [←len,abs_of_pos pos,raw,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,ν.norm_one,mul_one,
        Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ut)]
      linarith
    exact inside.elim (fun h => out (interior_subset (h hit))) (fun h => h (mem_ball_self positive) hy)
  refine ⟨x,?_⟩
  rw [←len,abs_of_nonpos nonpos,neg_smul,sub_neg_eq_add,←raw]

include v in
/-- The physical inward normal map is injective on its entire given
one-sided strip. The physical disk embedding makes the material collar
coordinates sufficient for this conclusion. -/
theorem inward_normal_injective :
    InjOn (fun z : RoundBall.Boundary d × ℝ => F.boundaryMap z.1-z.2 • ν.map z.1)
      (univ ×ˢ Ico 0 R) := by
  rintro ⟨x,s⟩ ⟨_,h₁,h₂⟩ ⟨y,t⟩ ⟨_,k₁,k₂⟩ eq
  have image (n : RoundBall.Boundary d) (r : ℝ) (hr : 0≤r) (fit : r<R) :
      F.map (v.chart (n,inwardHalf r))=F.boundaryMap n-r • ν.map n := by
    have src : (n,inwardHalf r)∈v.chart.source := by
      rw [v.source_eq]; change max 0 r<R; rwa [max_eq_right hr]
    simpa only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right hr] using!
      v.normal_formula (n,inwardHalf r) src
  have both := F.injective ((image x s h₁ h₂).trans (eq.trans (image y t k₁ k₂).symm))
  have coords := v.chart.injOn (x₁:=(x,inwardHalf s)) (x₂:=(y,inwardHalf t))
    (by rw [v.source_eq]; change max 0 s<R; rwa [max_eq_right h₁])
    (by rw [v.source_eq]; change max 0 t<R; rwa [max_eq_right k₁]) both
  exact Prod.ext (show x=y from congrArg Prod.fst coords) (by
    have h := congrArg (fun z : RoundBall.Boundary d × EuclideanHalfSpace 1 => z.2.val 0) coords
    simpa only [inwardHalf_coord,max_eq_right h₁,max_eq_right k₁] using h)

include v hR in
/-- The metric depth coincides with the physical inward normal parameter
throughout the original inward collar, including its zero section. -/
theorem inward_normal_depth (x : RoundBall.Boundary d) {t : ℝ} (ht : 0≤t) (fit : t<R) :
    let y := F.boundaryMap x-t • ν.map x
    y∈F.image ∧ infDist y (frontier F.image)=t := by
  intro y
  have src : (x,inwardHalf t)∈v.chart.source := by
    rw [v.source_eq]; change max 0 t<R; rwa [max_eq_right ht]
  have form := v.normal_formula (x,inwardHalf t) src
  have phys : F.map (v.chart (x,inwardHalf t))=y := by
    simpa only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right ht] using! form
  have hy : y∈F.image := ⟨_,phys⟩
  obtain ⟨z,oz⟩ := inward_nearest_exists F v hR hy
  have len : dist y (F.boundaryMap x)=t := by
    have h := F.toImmersedRegion.normalTube_dist ν x (-t)
    simpa only [normalTube,neg_smul,←sub_eq_add_neg,abs_neg,abs_of_nonneg ht] using! h
  have bd : infDist y (frontier F.image) ≤ t := (infDist_le_dist_of_mem
    (F.boundaryMap_range_eq_frontier ▸ mem_range_self x)).trans len.le
  have same := inward_normal_injective F v (x₁:=(z,infDist y (frontier F.image))) (x₂:=(x,t))
    ⟨trivial,infDist_nonneg,bd.trans_lt fit⟩ ⟨trivial,ht,fit⟩ oz
  exact ⟨hy,congrArg Prod.snd same⟩
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.inward_normal_depth
