import ExtendibilityPaper.SectionNine.MergingLoweredCentralDisk
import ExtendibilityPaper.SectionNine.MergingCutCornerChart

/-! The smooth disk obtained by lowering the cap faces is an inward
rounding of the actual middle piece. The possible loss of points is confined
to an explicit strip in the height and wall coordinates at its two cuts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "middle" => centralCutRegion F i ν hs tube b
local notation "U" => seamTop F outN outTube b
local notation "V" => fun j => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "ray" => F.outerBoundaryMap ν hs tube
local notation "endBody" => fun χ => loweredBody F i ν hs tube b c χ (b/16)

theorem smoothMax_nonpos_of_far {ε u v : ℝ} (he : 0<ε) (hu : u≤0) (hv : v≤0)
    (far : u≤ -2*ε ∨ v≤ -2*ε) : smoothMax ε u v≤0 := by
  by_cases first : v+ε≤u
  · rwa [smoothMax_of_le he first]
  by_cases second : u+ε≤v
  · rwa [smoothMax_of_ge he second]
  apply (smoothMax_le_add he (le_of_not_ge first)).trans
  rcases far with h|h <;> linarith

include H in
private theorem original_of_lowered {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    {x : Ambient d} (h : x∈endBody χ) : x∈T := by
  refine ⟨h.1,fun j => ?_⟩
  have both := max_le_iff.mp h.2
  have le : loweredWall F i ν hs tube b c (fun y => b/16*χ y) j x ≤0 := by
    cases j <;> first | exact both.1 | exact both.2
  apply le_trans _ le
  have ep := mul_pos H.hc0 H.hb
  unfold roundedTrench loweredWall smoothMax
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ep.le
  exact monotone_softPlus (div_le_div_of_nonneg_right
    (by linarith [mul_nonneg (show 0≤b/16 by linarith [H.hb]) (bound x).1]) ep.le)

include H in
theorem lowered_subset_middle {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) : endBody χ ⊆ T ∩ middle := by
  intro x hit
  have orig := original_of_lowered F i ν hs tube H bound hit
  refine ⟨orig,?_⟩
  by_contra outside
  obtain ⟨j,q,hq,n,slab,rfl⟩ := (tube_cut_cover F i ν hs tube H orig).resolve_left outside
  have hb := H.hb
  have bs := H.hbs
  have hn : |n|<s := by rw [abs_of_pos (by linarith [slab.1] : 0<n)]; linarith [slab.2]
  have walls (k : Bool) := (le_smoothMax_right (mul_pos H.hc0 hb) _ _).trans (orig.2 k)
  have sectionHeight : F.signedNormalHeight outN outTube (ray n q)=n := F.signedNormalHeight_normalTube outN outTube q n hn
  have one := ((sel q n (abs_le.mpr ⟨by linarith [slab.1],by linarith [slab.2]⟩)
    (fun k => (walls k).trans (by linarith))).1 ⟨j,hq⟩).self_of_nhds
  have top := (le_smoothMax_left (mul_pos H.hc0 hb) _ _).trans ((le_max_left _ _).trans hit.2)
  change F.signedNormalHeight outN outTube (ray n q)-b/2+b/16*χ (ray n q)≤0 at top
  rw [sectionHeight,one,mul_one] at top
  apply outside
  apply Or.inl
  apply (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) (by positivity)).mpr
  have dist := F.infDist_image_normalRay ν hs tube q n hn
  rw [max_eq_right (by linarith [slab.1] : 0≤n)] at dist
  exact dist.trans_le (by linarith)

include H in
/-- Points removed by the smoothing are on a cap sheet and within two
smoothing widths of both the cutting plane and a trench wall. -/
theorem middle_diff_lowered {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) (hc : c≤1/128) {x : Ambient d}
    (orig : x∈T ∩ middle) (removed : x∉endBody χ) :
    ∃ (q : Boundary d) (n : ℝ) (j : Bool), q∈cap i j ∧ ray n q=x ∧
      7*b/16-2*(c*b)<n ∧ n≤7*b/16 ∧ -2*(c*b)<V j x ∧ V j x≤0 := by
  have hb := H.hb
  have bs := H.hbs
  let ε := c*b
  have he : 0<ε := mul_pos H.hc0 hb
  have small : ε≤b/128 := by dsimp [ε]; linarith [mul_le_mul_of_nonneg_right hc hb.le]
  let u := U x+(b/16)*χ x
  have uLe : u≤U x+b/16 := by dsimp [u]; linarith [mul_le_mul_of_nonneg_left (bound x).2 (show 0≤b/16 by positivity)]
  have existsBad : ∃ k, 0<smoothMax ε u (V k x) := by
    by_contra! h
    exact removed ⟨orig.1.1,max_le (h false) (h true)⟩
  obtain ⟨k,bad⟩ := existsBad
  have walls (j : Bool) : V j x≤0 := (le_smoothMax_right he _ _).trans (orig.1.2 j)
  have top : U x≤0 := (le_smoothMax_left he _ _).trans (orig.1.2 k)
  have lowU : -2*ε<u := lt_of_not_ge (fun h => (not_lt_of_ge
    (smoothMax_nonpos_of_far he (by linarith) (walls k) (Or.inl h))) bad)
  have strip : |U x|≤b/12 := abs_le.mpr ⟨by linarith,by linarith⟩
  have inside : x∈thickening s (range F.boundaryMap) := by
    by_contra off
    have eq : U x= -b/2 := by simp [seamTop,SmoothDiskEmbedding.signedNormalHeight,off]; ring
    linarith [(abs_le.mp strip).1]
  let z := F.toImmersedRegion.normalTubeCoordinates outN outTube ⟨x,inside⟩
  let q := z.val.1
  let n := z.val.2
  have coord : ray n q=x := F.toImmersedRegion.normalTubeCoordinates_right outN outTube _
  have height : U x=n-b/2 := congrArg (fun v : ℝ => v-b/2) (F.signedNormalHeight_eq_coordinate outN outTube inside)
  obtain ⟨capSide,bandSide⟩ := sel q n (height ▸ strip) (fun j => coord ▸ (walls j).trans (by linarith))
  rw [coord] at capSide bandSide
  have capped : ∃ j,q∈cap i j := by
    by_contra no
    have banded : q∈band i := fun h => no (h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩))
    have zero := (bandSide banded).self_of_nhds
    have eq : u=U x := by simp [u,zero]
    rw [eq] at bad
    exact (not_lt_of_ge (orig.1.2 k)) bad
  obtain ⟨j,hq⟩ := capped
  have one := (capSide ⟨j,hq⟩).self_of_nhds
  have uq : u=n-7*b/16 := by dsimp [u]; rw [one,height]; ring
  have below : n≤7*b/16 := by
    by_contra! above
    exact above.ne' (cap_height_eq_cut_of_mem_middle F i ν hs tube H hq
      (n:=n) ⟨above.le,by linarith⟩ (coord ▸ orig.1) (coord ▸ orig.2))
  have nearWall : -2*ε<V k x := lt_of_not_ge fun h =>
    (not_lt_of_ge (smoothMax_nonpos_of_far he (by linarith) (walls k) (Or.inr h))) bad
  have same : k=j := by
    by_contra different
    have sep : ∀ y∈F.boundaryMap '' rim i k, s≤dist (F.boundaryMap q) y := by
      intro y hy
      have capy := rimImage_subset_capImage F i k hy
      cases j <;> cases k <;> try exact (different rfl).elim
      · exact H.sep _ ⟨q,hq,rfl⟩ _ capy
      · exact dist_comm y _ ▸ H.sep _ capy _ ⟨q,hq,rfl⟩
    have npos : 0<n := by linarith
    have dist : dist x (F.boundaryMap q)=n := coord ▸
      (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos npos)
    have far : 5*b/8≤ infDist x (F.boundaryMap '' rim i k) := by
      apply (le_infDist (physical_rim_nonempty F i H.dim k)).mpr
      intro y hy
      have tri := dist_triangle (F.boundaryMap q) x y
      rw [dist_comm _ x,dist] at tri
      linarith [sep y hy]
    have lim := (le_smoothMax_right he _ _).trans_eq (roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 far)
    change V k x≤U x at lim
    linarith
  exact ⟨q,n,j,hq,coord,by linarith,below,same ▸ nearWall,walls j⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.middle_diff_lowered
