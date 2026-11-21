import ExtendibilityPaper.SectionNine.MergingCutDecomposition
import ExtendibilityPaper.SectionNine.MergingCutWallCoordinates

/-! Smooth corner charts for the two sides of the cuts in the physical tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

private def openCap (j : Bool) : Set (Boundary d) :=
  if j then {p | 1/2 < p.val i} else {p | p.val i < -1/2}

omit [NeZero d] in
private theorem openCap_subset (j : Bool) : openCap i j ⊆ cap i j := by
  intro q h
  cases j
  · exact (show q.val i < -(1:ℝ)/2 from h).le
  · exact (show (1:ℝ)/2 < q.val i from h).le

private theorem cut_cap_neighborhood {b : ℝ} (hb : 0<b) (bs : b≤s/4) (j : Bool)
    (q : Boundary d) (hq : q∈openCap i j) :
    ∀ᶠ y in 𝓝 (F.outerBoundaryMap ν hs tube (7*b/16) q),
      ∃ p∈openCap i j, ∃ n∈Ioo 0 (b/2), F.outerBoundaryMap ν hs tube n p=y := by
  let e := F.toImmersedRegion.normalTubeHomeomorph outN outTube hs
  have op : IsOpen (openCap i j) := by
    cases j
    · exact isOpen_lt (continuous_boundary_coordinate i) continuous_const
    · exact isOpen_lt continuous_const (continuous_boundary_coordinate i)
  let P := {p : Boundary d × ℝ // p∈(univ : Set (Boundary d)) ×ˢ Ioo (-s) s}
  let S : Set P := Subtype.val ⁻¹' (openCap i j ×ˢ Ioo 0 (b/2))
  let f : P → Ambient d := Subtype.val ∘ e
  have fo : IsOpenMap f := isOpen_thickening.isOpenEmbedding_subtypeVal.isOpenMap.comp e.isOpenMap
  let p : P := ⟨(q,7*b/16),trivial,by constructor <;> linarith⟩
  have nb := (fo S ((op.prod isOpen_Ioo).preimage continuous_subtype_val)).mem_nhds
    (mem_image_of_mem f (show p∈S from ⟨hq,by change 0<7*b/16 ∧ 7*b/16<b/2; constructor <;> linarith⟩))
  filter_upwards [nb] with y hy
  obtain ⟨⟨⟨p,n⟩,_⟩,⟨ok,h⟩,eq⟩ := hy
  exact ⟨p,ok,n,h,eq⟩

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c

include H in
private theorem cut_region_tests (j : Bool) (q : Boundary d) (hq : q∈openCap i j)
    {n : ℝ} (hn : n∈Ioo 0 (b/2)) :
    let x := F.outerBoundaryMap ν hs tube n q
    (x∈centralCutRegion F i ν hs tube b ↔ n≤7*b/16) ∧
      (x∈raisedEndCaps F i ν hs tube b ↔ 7*b/16≤n) ∧
      (x∈T ↔ roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x≤0) := by
  intro x
  have hb := H.hb
  have bs := H.hbs
  have strip {t : ℝ} (h : t∈Icc (7*b/16) (b/2)) : |t|<s := by
    rw [abs_of_pos (by linarith [h.1])]; linarith [h.2]
  have hn' : |n|<s := by rw [abs_of_pos hn.1]; linarith [hn.2]
  have eqCoord {p : Boundary d} {t : ℝ} (h : t∈Icc (7*b/16) (b/2))
      (eq : F.outerBoundaryMap ν hs tube t p=x) : (p,t)=(q,n) :=
    outTube ⟨trivial,abs_lt.mp (strip h)⟩ ⟨trivial,abs_lt.mp hn'⟩ eq
  have off : x∈cthickening (7*b/16) F.image ↔ n≤7*b/16 := by
    have dist : infDist x F.image=n := (F.infDist_image_normalRay ν hs tube q n hn').trans (max_eq_right hn.1.le)
    have iff : x∈cthickening (7*b/16) F.image ↔ infDist x F.image≤7*b/16 :=
      ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) (by positivity)
    rwa [dist] at iff
  have cap := openCap_subset i j hq
  refine ⟨⟨?_,fun h => Or.inl (off.mpr h)⟩,⟨?_,fun h => ⟨j,q,cap,n,⟨h,hn.2.le⟩,rfl⟩⟩,?_⟩
  · rintro (low|⟨⟨p,t⟩,⟨lat,slab⟩,eq⟩)
    · exact off.mp low
    · have e : p=q := congrArg Prod.fst (eqCoord slab eq)
      subst p
      cases j
      · exact ((not_lt_of_ge lat.1) hq).elim
      · exact ((not_lt_of_ge lat.2) hq).elim
  · rintro ⟨k,p,_,t,slab,eq⟩
    have e : t=n := congrArg Prod.snd (eqCoord slab eq)
    exact e ▸ slab.1
  · have near : dist x (F.boundaryMap q)=n := (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos hn.1)
    have inside : x∈thickening s (range F.boundaryMap) := mem_thickening_iff.mpr ⟨_,mem_range_self _,near.trans_lt (by linarith [hn.2])⟩
    have far : 5*b/8 ≤ infDist x (F.boundaryMap '' rim i (!j)) := by
      apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
      intro y hy
      have other := rimImage_subset_capImage F i (!j) hy
      have apart : s≤dist (F.boundaryMap q) y := by
        cases j
        · exact H.sep _ ⟨q,cap,rfl⟩ _ other
        · exact dist_comm y _ ▸ H.sep _ other _ ⟨q,cap,rfl⟩
      have tri := dist_triangle (F.boundaryMap q) x y
      rw [dist_comm _ x,near] at tri
      linarith [hn.2]
    rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H inside,wholeTrench_le_zero_iff]
    refine ⟨fun all => all j,fun h k => ?_⟩
    by_cases eq : k=j
    · exact eq ▸ h
    · have other : k= !j := by cases j <;> cases k <;> simp_all
      rw [other,roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 far]
      exact (le_smoothMax_left (mul_pos H.hc0 hb) _ _).trans h

include H in
/-- At the cut edge the middle and end of the actual tube are the two
opposite quadrants of a half-space, in a single smooth chart. -/
theorem cut_corner_chart (j : Bool) (q : Boundary d) (hq : q∈cap i j)
    (edge : seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (F.outerBoundaryMap ν hs tube (7*b/16) q)=0) :
    let x := F.outerBoundaryMap ν hs tube (7*b/16) q
    let f := cutWallCoordinates F i ν hs tube j b
    ∃ e : OpenPartialHomeomorph (Ambient d) ((ℝ × ℝ) × (fderiv ℝ f x).ker),
      x∈e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y,(e y).1=f y) ∧ ∀ y∈e.source,
        (y∈T ∩ centralCutRegion F i ν hs tube b ↔ (e y).1.2≤0 ∧ (e y).1.1≤ -b/16) ∧
        (y∈T ∩ raisedEndCaps F i ν hs tube b ↔ (e y).1.2≤0 ∧ -b/16≤(e y).1.1) := by
  intro x f
  have hb := H.hb
  have bs := H.hbs
  have hs' : |7*b/16|<s := by rw [abs_of_pos (by positivity)]; linarith
  have height := F.signedNormalHeight_normalTube outN outTube q _ hs'
  change F.signedNormalHeight outN outTube x=7*b/16 at height
  let U := seamTop F outN outTube b
  let V := seamWall F outN outTube (F.boundaryMap '' rim i j) b
  change V x=0 at edge
  have top : U x= -b/16 := by dsimp [U,seamTop]; rw [height]; ring
  have noRim (hit : q∈rim i j) : False := by
    have close : infDist x (F.boundaryMap '' rim i j) ≤ 7*b/16 :=
      (infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap hit)).trans_eq
        ((F.toImmersedRegion.normalTube_dist outN q (7*b/16)).trans (abs_of_pos (by positivity)))
    have bound := mul_self_le_mul_self infDist_nonneg close
    have eq := edge
    unfold V seamWall trenchFunction at eq
    rw [height,div_eq_zero_iff] at eq
    rcases eq with h|h <;> nlinarith [sq_pos_of_pos hb]
  have oq : q∈openCap i j := by
    cases j
    · exact lt_of_le_of_ne hq (fun eq => noRim eq)
    · exact lt_of_le_of_ne hq (fun eq => noRim eq.symm)
  have h1 : |(f x).1|≤b/12 := by change |U x|≤_; rw [top,abs_of_nonpos (by linarith : -b/16≤0)]; linarith
  have h2 : |(f x).2|≤b/32 := by change |V x|≤_; rw [edge,abs_zero]; positivity
  obtain ⟨e,base,coord,se,si⟩ := cut_wall_chart F i ν hs tube H j x h1 h2
  have inT : x∈thickening s (range F.boundaryMap) := mem_thickening_iff.mpr ⟨_,mem_range_self _,
    (F.toImmersedRegion.normalTube_dist outN q (7*b/16)).trans_lt hs'⟩
  obtain ⟨ucon,vcon⟩ := continuousAt_seam F i ν hs tube H j inT
  have gap : U x+c*b<V x := by rw [top,edge]; nlinarith [mul_le_mul_of_nonneg_right H.hc1 hb.le]
  have localTests : ∀ᶠ y in 𝓝 x,
      (y∈T ∩ centralCutRegion F i ν hs tube b ↔ V y≤0 ∧ U y≤ -b/16) ∧
      (y∈T ∩ raisedEndCaps F i ν hs tube b ↔ V y≤0 ∧ -b/16≤U y) := by
    filter_upwards [cut_cap_neighborhood F i ν hs tube hb bs j q oq,
      (ucon.add continuousAt_const).eventually_lt vcon gap] with y coords shift
    obtain ⟨p,hp,n,hn,rfl⟩ := coords
    obtain ⟨mid,ends,body⟩ := cut_region_tests F i ν hs tube H j p hp hn
    rw [roundedTrench_eq_seamWall F outN outTube hb H.hc0 shift.le] at body
    have hgt : U (F.outerBoundaryMap ν hs tube n p)=n-b/2 := by
      unfold U seamTop
      exact congrArg (fun a : ℝ => a-b/2) (F.signedNormalHeight_normalTube outN outTube p n (by rw [abs_of_pos hn.1]; linarith [hn.2]))
    simp only [mem_inter_iff,mid,ends,body,hgt]
    exact ⟨and_congr_right fun _ => by constructor <;> intro h <;> linarith,
      and_congr_right fun _ => by constructor <;> intro h <;> linarith⟩
  obtain ⟨W,sub,op,inside⟩ := _root_.mem_nhds_iff.mp localTests
  let e' := e.restr W
  have dom : e'.source=e.source∩W := e.restr_source' W op
  have inc : e'.source⊆e.source := fun _ h => (dom ▸ h).1
  refine ⟨e',dom ▸ ⟨base,inside⟩,se.mono inc,si.mono (fun y hy => ?_),coord,?_⟩
  · exact hy.1
  · intro y hy
    have ec : (e' y).1=f y := coord y
    rw [ec]
    exact sub ((dom ▸ hy).2)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_corner_chart
