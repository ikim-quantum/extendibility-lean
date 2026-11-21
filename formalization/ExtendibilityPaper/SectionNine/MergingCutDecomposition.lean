import ExtendibilityPaper.SectionNine.MergingCutEnds

/-! The two cutting disks split the actual merging bridge into the embedded
ends and a closed subset of the original tube sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- Below the cutting height keep the whole tube. Above it keep only the
closed latitude band. Its endpoints lie inside the two removed trenches. -/
def centralCutRegion (b : ℝ) : Set (Ambient d) :=
  cthickening (7*b/16) F.image ∪ WorkingCollar.normalTube F.toImmersedRegion outN ''
    (((fun q : Boundary d => q.val i) ⁻¹' Icc (-(1:ℝ)/2) (1/2)) ×ˢ Icc (7*b/16) (b/2))

theorem isClosed_centralCutRegion (b : ℝ) : IsClosed (centralCutRegion F i ν hs tube b) := by
  have closed := (isClosed_Icc (a:= -(1:ℝ)/2) (b:=1/2)).preimage (continuous_boundary_coordinate i)
  have ct : Continuous (WorkingCollar.normalTube F.toImmersedRegion outN) :=
    (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
      (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  exact isClosed_cthickening.union ((closed.isCompact.prod isCompact_Icc).image ct).isClosed

private theorem in_offset {r : ℝ} (hr : 0≤r) (x : Ambient d) :
    x∈cthickening r F.image ↔ infDist x F.image≤r :=
  ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) hr

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
include H
local notation "middle" => centralCutRegion F i ν hs tube b
local notation "ends" => raisedEndCaps F i ν hs tube b

/-- Every point on the actual tube belongs to the middle or an end. -/
theorem tube_cut_cover : T ⊆ middle ∪ ends := by
  intro x hit
  have hb := H.hb
  have bs := H.hbs
  by_cases below : x∈cthickening (7*b/16) F.image
  · exact Or.inl (Or.inl below)
  have wide : x∈thickening s F.image := cthickening_subset_thickening' hs (by linarith : b/2<s) _ hit.1
  rw [F.thickening_image_eq_union_outward_band ν hs tube hs le_rfl] at wide
  rcases wide with inside|⟨⟨q,n⟩,⟨_,lo,hi⟩,rfl⟩
  · exact (below (self_subset_cthickening _ inside)).elim
  have dist := F.infDist_image_normalRay ν hs tube q n (by rwa [abs_of_nonneg lo])
  rw [max_eq_right lo] at dist
  have hlow : 7*b/16<n := lt_of_not_ge (fun h => below ((in_offset F (by positivity) _).mpr (dist.trans_le h)))
  have htop := (in_offset F (half_pos hb).le _).mp hit.1
  have slab : n∈Icc (7*b/16) (b/2) := ⟨hlow.le,dist.symm.trans_le htop⟩
  by_cases left : q.val i≤ -(1:ℝ)/2
  · exact Or.inr ⟨false,q,left,n,slab,rfl⟩
  by_cases right : 1/2≤q.val i
  · exact Or.inr ⟨true,q,right,n,slab,rfl⟩
  exact Or.inl (Or.inr ⟨(q,n),⟨⟨(lt_of_not_ge left).le,(lt_of_not_ge right).le⟩,slab⟩,rfl⟩)

/-- No tube point in the cutting slab projects normally onto a cap rim. -/
private theorem no_rim_in_slab (j : Bool) {q : Boundary d} (rimq : q∈rim i j)
    {n : ℝ} (slab : n∈Icc (7*b/16) (b/2)) : F.outerBoundaryMap ν hs tube n q∉T := by
  intro hit
  let x := F.outerBoundaryMap ν hs tube n q
  let Γ := F.boundaryMap '' rim i j
  have hb := H.hb
  have bs := H.hbs
  have nonneg : 0≤n := by linarith [slab.1]
  have ht : F.signedNormalHeight outN outTube x=n :=
    F.signedNormalHeight_normalTube outN outTube q n (by rw [abs_of_nonneg nonneg]; linarith [slab.2])
  have near : dist x (F.boundaryMap q)=n := (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_nonneg nonneg)
  have close : infDist x Γ≤n := (infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap rimq)).trans_eq near
  have wall : seamWall F outN outTube Γ b x≤0 :=
    (le_smoothMax_right (mul_pos H.hc0 hb) _ _).trans (hit.2 j)
  rw [seamWall,trenchFunction,ht,div_le_iff₀ hb] at wall
  have hsq := mul_self_le_mul_self infDist_nonneg close
  have limit := mul_nonneg (sub_nonneg.mpr slab.1) (sub_nonneg.mpr slab.2)
  nlinarith [sq_pos_of_pos hb,mul_le_mul_of_nonneg_right slab.1 hb.le]

theorem cap_height_eq_cut_of_mem_middle {q : Boundary d} {j : Bool} (hq : q∈cap i j)
    {n : ℝ} (slab : n∈Icc (7*b/16) (b/2)) (ht : F.outerBoundaryMap ν hs tube n q∈T)
    (hm : F.outerBoundaryMap ν hs tube n q∈middle) : n=7*b/16 := by
  have hb := H.hb
  have bs := H.hbs
  have strip {u : ℝ} (h : u∈Icc (7*b/16) (b/2)) : |u|<s := by
    rw [abs_of_pos (by linarith [h.1])]; linarith [h.2]
  rcases hm with h|⟨⟨p,t⟩,⟨latitude,slab'⟩,eq⟩
  · have bound := (in_offset F (by positivity) _).mp h
    have dist := F.infDist_image_normalRay ν hs tube q n (strip slab)
    rw [max_eq_right (by linarith [slab.1] : 0≤n)] at dist
    exact le_antisymm (dist ▸ bound) slab.1
  · have id : (p,t)=(q,n) := outTube ⟨trivial,abs_lt.mp (strip slab')⟩ ⟨trivial,abs_lt.mp (strip slab)⟩ eq
    have same : p=q := congrArg Prod.fst id
    subst p
    have rimq : q∈rim i j := by
      cases j
      · exact le_antisymm hq latitude.1
      · exact le_antisymm latitude.2 hq
    exact (no_rim_in_slab F i ν hs tube H j rimq slab ht).elim

/-- The intersection of the middle and end tube portions is precisely the
two previously parametrized smooth disks. -/
theorem tube_cut_intersection :
    (T ∩ middle) ∩ ends = ⋃ j,attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
  ext x
  constructor
  · rintro ⟨⟨ht,hm⟩,j,q,hq,n,slab,rfl⟩
    have eq := cap_height_eq_cut_of_mem_middle F i ν hs tube H hq slab ht hm
    subst n
    apply mem_iUnion.mpr
    exact ⟨j,tube_cut_eq_disk F i ν hs tube H j ▸ ⟨⟨q,hq,rfl⟩,ht⟩⟩
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    rw [←tube_cut_eq_disk F i ν hs tube H j] at hj
    obtain ⟨⟨q,hq,rfl⟩,ht⟩ := hj
    have hb := H.hb
    have bs := H.hbs
    have dist := F.infDist_image_normalRay ν hs tube q (7*b/16)
      (by rw [abs_of_pos (by positivity)]; linarith)
    rw [max_eq_right (by positivity)] at dist
    exact ⟨⟨ht,Or.inl ((in_offset F (by positivity) _).mpr dist.le)⟩,j,q,hq,_,⟨le_rfl,by linarith⟩,rfl⟩

/-- No point of the middle piece is identified with an annular occurrence:
the gluing cores lie strictly above the cutting disks on the cap sides. -/
theorem central_cut_avoids_seam : Disjoint (T ∩ middle) (⋃ j,windowCore F i ν hs tube j b) := by
  apply disjoint_left.mpr
  rintro x ⟨ht,hm⟩ hk
  obtain ⟨j,core⟩ := mem_iUnion.mp hk
  have hb := H.hb
  obtain ⟨_,q,hq,n,hn,eq,height⟩ := faceWindow_foot F i ν hs tube j H.hb
    (windowCore_subset_faceWindow F i ν hs tube j H.hb core)
  have near := core.2.1
  rw [seamTop,height] at near
  have lo := (abs_le.mp near).1
  have le : seamTop F outN outTube b x≤0 :=
    (le_smoothMax_left (mul_pos H.hc0 hb) _ _).trans (ht.2 j)
  rw [seamTop,height] at le
  change F.outerBoundaryMap ν hs tube n q=x at eq
  rw [←eq] at ht hm
  have cut := cap_height_eq_cut_of_mem_middle F i ν hs tube H hq (n:=n) ⟨by linarith,by linarith⟩ ht hm
  linarith

/-- Closed pieces of the actual quotient cover the material and overlap
only on the tube occurrences of the two smooth cutting disks. -/
theorem material_cut_decomposition {A W R : Set (Ambient d)} {r : ℝ}
    (Q : MaterialCollar.Overlap T A (⋃ j,windowCore F i ν hs tube j b) W R r) :
    let M := Q.tubePoint '' (Subtype.val ⁻¹' middle)
    let E := range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends)
    IsClosed M ∧ IsClosed E ∧ M ∪ E = univ ∧
      M ∩ E = Q.tubePoint '' (Subtype.val ⁻¹' (⋃ j,attachingDisk F i ν hs tube j (7*b/8) (11/784))) := by
  intro M E
  have := Q.compactSpace_tube
  have := Q.compactSpace_annulusPiece
  have compactM : IsCompact M := ((isClosed_centralCutRegion F i ν hs tube b).preimage
    continuous_subtype_val).isCompact.image Q.continuous_tubePoint
  have compactE : IsCompact E := (isCompact_range Q.continuous_annulusPoint).union
    (((isCompact_raisedEndCaps F i ν hs tube b).isClosed.preimage continuous_subtype_val).isCompact.image
      Q.continuous_tubePoint)
  refine ⟨compactM.isClosed,compactE.isClosed,eq_univ_of_forall (fun x => ?_),?_⟩
  · rcases Q.bridge_cover x with ⟨t,rfl⟩|⟨y,rfl⟩
    · rcases tube_cut_cover F i ν hs tube H t.property with mid|cap
      · exact Or.inl ⟨t,mid,rfl⟩
      · exact Or.inr (Or.inr ⟨t,cap,rfl⟩)
    · exact Or.inr (Or.inl (mem_range_self y))
  · ext x
    constructor
    · rintro ⟨⟨t,hm,rfl⟩,he⟩
      rcases he with ⟨y,eq⟩|⟨u,hu,eq⟩
      · have core := (Q.tubePoint_eq_annulusPoint_iff.mp eq.symm).2
        exact (disjoint_left.mp (central_cut_avoids_seam F i ν hs tube H) ⟨t.property,hm⟩ core).elim
      · have ut := Q.tubePoint_injective eq
        subst u
        refine ⟨t,?_,rfl⟩
        change t.val∈⋃ j,attachingDisk F i ν hs tube j (7*b/8) (11/784)
        rw [←tube_cut_intersection F i ν hs tube H]
        exact ⟨⟨t.property,hm⟩,hu⟩
    · rintro ⟨t,hd,rfl⟩
      change t.val∈⋃ j,attachingDisk F i ν hs tube j (7*b/8) (11/784) at hd
      rw [←tube_cut_intersection F i ν hs tube H] at hd
      exact ⟨⟨t,hd.1.2,rfl⟩,Or.inr ⟨t,hd.2,rfl⟩⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.material_cut_decomposition
