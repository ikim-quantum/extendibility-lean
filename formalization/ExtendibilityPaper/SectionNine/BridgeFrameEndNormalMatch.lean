import ExtendibilityPaper.SectionNine.BridgeFrameDiskDepth

/-! Match the inward side of the host at an attached boundary component
to the actual outward normal and distance shell of its smooth filling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

theorem matched_outer_normal (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
    (jo : IsOpen (range j)) (face : range (f.boundaryMap ∘ j)=frontier F.image)
    (v : f.UnitNormal)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j n)-s • v.map (j n)∈F.image)
    (nF : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0<R)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion nF) (univ ×ˢ Ioo (-R) R))
    (x n : RoundBall.Boundary d) (hx : F.boundaryMap x=f.boundaryMap (j n)) :
    (F.outwardNormal nF hR tube).map x=v.map (j n) := by
  let n' := F.outwardNormal nF hR tube
  let b := R/2
  have bp : 0<b := half_pos hR
  have small : |b|<R := (abs_of_pos bp).trans_lt (half_lt_self hR)
  let z := F.normalRay n' x b
  have minF := F.toImmersedRegion.normalTube_isNearest n' (F.outwardNormal_normalTube_injOn _ _ _) x b small
  have localMin : IsLocalMin (fun k => dist z (f.boundaryMap k)) (j n) := by
    filter_upwards [jo.mem_nhds (mem_range_self n)] with k hk
    obtain ⟨n₁,rfl⟩ := hk
    have mem : f.boundaryMap (j n₁)∈range F.boundaryMap := by rw [F.boundaryMap_range_eq_frontier,←face]; exact mem_range_self n₁
    obtain ⟨x₁,eq⟩ := mem
    change dist z (f.boundaryMap (j n))≤dist z (f.boundaryMap (j n₁))
    rw [←hx,←eq]
    exact minF x₁
  obtain ⟨t,hit,len⟩ := f.normal_direction_of_isLocalMin_dist v z (j n) localMin
  have distEq : dist z (f.boundaryMap (j n))=b := hx ▸ (F.toImmersedRegion.normalTube_dist n' x b).trans (abs_of_pos bp)
  have scaled : b • n'.map x=t • v.map (j n) := by
    change F.boundaryMap x + b • n'.map x=_ at hit
    rw [hx] at hit; exact add_left_cancel hit
  rcases abs_choice t with sgn | sgn
  · rw [sgn,distEq] at len
    rw [len] at scaled
    exact smul_right_injective (Ambient d) bp.ne' scaled
  · rw [sgn,distEq] at len
    have neg : t= -b := by linarith
    rw [neg,neg_smul,←smul_neg] at scaled
    have flip := smul_right_injective (Ambient d) bp.ne' scaled
    have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s ∧ s<R := by
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),(gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds] with s lo hi
      exact ⟨lo,hi⟩
    obtain ⟨s,hs,hpos,hsmall⟩ := ((inward n).and ev).exists
    have mem : F.normalRay n' x s∈F.image := by
      change F.boundaryMap x+s • n'.map x∈F.image
      simpa only [hx,flip,smul_neg,sub_eq_add_neg] using hs
    exact ((not_le_of_gt hpos) ((F.outwardNormal_mem_image_iff nF hR tube x ((abs_of_pos hpos).trans_lt hsmall)).mp mem)).elim

theorem normal_readout_covers_distance_shell (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
    (jo : IsOpen (range j)) (face : range (f.boundaryMap ∘ j)=frontier F.image)
    (v : f.UnitNormal)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j n)-s • v.map (j n)∈F.image) :
    ∃ a : ℝ, 0<a ∧ ∀ r, 0<r → r<a →
      (fun p : RoundBall.Boundary d × Icc (0:ℝ) r => f.boundaryMap (j p.1)-p.2.val • v.map (j p.1)) '' univ =
        F.image ∩ {y | infDist y (frontier F.image)≤r} := by
  obtain ⟨a,ha,ht⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F)
    (F.map.contMDiff.comp contMDiff_snd)
  obtain ⟨_,nF,_,tube⟩ := ht 0
  let n := F.outwardNormal nF ha tube
  let tube' := F.outwardNormal_normalTube_injOn nF ha tube
  have feet : range F.boundaryMap=range (f.boundaryMap ∘ j) := F.boundaryMap_range_eq_frontier.trans face.symm
  refine ⟨a,ha,fun r hr small => ?_⟩
  ext y
  constructor
  · rintro ⟨⟨p,s⟩,_,rfl⟩
    obtain ⟨x,hx⟩ := feet.symm ▸ (mem_range_self (f:=f.boundaryMap ∘ j) p)
    have same := matched_outer_normal F j jo face v inward nF ha tube x p hx
    have eq : f.boundaryMap (j p)-s.val • v.map (j p)=F.normalRay n x (-s.val) := by
      change _=F.boundaryMap x + (-s.val) • n.map x
      change F.boundaryMap x=f.boundaryMap (j p) at hx
      rw [hx,show n.map x=v.map (j p) from same,neg_smul,sub_eq_add_neg]
    have asmall : |-s.val|<a := by rw [abs_neg,abs_of_nonneg s.property.1]; exact s.property.2.trans_lt small
    change f.boundaryMap (j p)-s.val • v.map (j p)∈_
    rw [eq]
    refine ⟨(F.outwardNormal_mem_image_iff _ _ _ x asmall).mpr (neg_nonpos.mpr s.property.1),?_⟩
    change infDist (F.normalRay n x (-s.val)) (frontier F.image)≤r
    have td : infDist (F.normalRay n x (-s.val)) (range F.boundaryMap)=|-s.val| := F.toImmersedRegion.normalTube_infDist n tube' x (-s.val) asmall
    rw [←F.boundaryMap_range_eq_frontier,td,abs_neg,abs_of_nonneg s.property.1]; exact s.property.2
  · rintro ⟨hi,hd⟩
    have ne : (range F.boundaryMap).Nonempty := ⟨_,mem_range_self (RoundBall.boundaryBasepoint d)⟩
    have near : y∈thickening a (range F.boundaryMap) := (mem_thickening_iff_infDist_lt ne).mpr (F.boundaryMap_range_eq_frontier.symm ▸ hd.trans_lt small)
    obtain ⟨⟨x,t⟩,⟨⟨_,hts⟩,eq⟩,_⟩ := F.toImmersedRegion.existsUnique_normalTube_coordinates n tube' y near
    change F.normalRay n x t=y at eq
    have ts : |t|<a := abs_lt.mpr hts
    have tneg := (F.outwardNormal_mem_image_iff nF ha tube x ts).mp (eq.symm ▸ hi)
    have td : infDist (F.normalRay n x t) (range F.boundaryMap)=|t| := F.toImmersedRegion.normalTube_infDist n tube' x t ts
    rw [eq,F.boundaryMap_range_eq_frontier,abs_of_nonpos tneg] at td
    obtain ⟨p,hx⟩ := feet ▸ (mem_range_self (f:=F.boundaryMap) x)
    have same := matched_outer_normal F j jo face v inward nF ha tube x p hx.symm
    refine ⟨(p,⟨-t,neg_nonneg.mpr tneg,td ▸ hd⟩),mem_univ _,?_⟩
    change f.boundaryMap (j p)-(-t) • v.map (j p)=y
    change F.boundaryMap x+t • n.map x=y at eq
    change f.boundaryMap (j p)=F.boundaryMap x at hx
    simpa only [hx,show n.map x=v.map (j p) from same,neg_smul,sub_neg_eq_add] using eq

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.normal_readout_covers_distance_shell
