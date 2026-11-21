import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedComplete
import ExtendibilityPaper.SectionNine.MergingMaterialCollarWindows

/-! A cap-side cross-section below each rounded attaching face of the merging
tube. At height 7b/16 the rounded wall has its original zero level. The cut
is itself the attaching disk for a slightly smaller scale. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- At the cutting height, intersecting the physical tube with the whole
raised cap gives exactly the indicated disk, including its boundary. -/
theorem tube_cut_eq_disk {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) :
    (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ roundedTubeBody F i ν hs tube b c =
      attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
  let n := 7*b/16
  have hb := H.hb
  have hbs := H.hbs
  have hn : 0<n := by dsimp [n]; positivity
  have hns : n<s := by dsimp [n]; linarith
  have scale : (7*b/8)/2=n := by dsimp [n]; ring
  have point (q : Boundary d) (hq : q∈cap i j) :
      F.outerBoundaryMap ν hs tube n q∈roundedTubeBody F i ν hs tube b c ↔
      q∈attachingBase F i ν hs tube j (7*b/8) (11/784) := by
    let x := F.outerBoundaryMap ν hs tube n q
    let Γ := F.boundaryMap '' rim i j
    have height : F.signedNormalHeight outN outTube x=n :=
      F.signedNormalHeight_normalTube outN outTube q n (by rwa [abs_of_pos hn])
    have near : dist x (F.boundaryMap q)=n := (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos hn)
    have inside : x∈thickening s (range F.boundaryMap) :=
      mem_thickening_iff.mpr ⟨_,mem_range_self _,near ▸ hns⟩
    have far : 5*b/8≤ infDist x (F.boundaryMap '' rim i (!j)) := by
      apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
      intro y hy
      have hc := rimImage_subset_capImage F i (!j) hy
      have sep : s ≤ dist (F.boundaryMap q) y := by
        cases j
        · exact H.sep _ ⟨q,hq,rfl⟩ _ hc
        · exact dist_comm y _ ▸ H.sep _ hc _ ⟨q,hq,rfl⟩
      have tri := dist_triangle y x (F.boundaryMap q)
      rw [near,dist_comm y x,dist_comm y (F.boundaryMap q)] at tri
      change dist (F.boundaryMap q) y ≤ dist x y + 7*b/16 at tri
      linarith
    let u := seamTop F outN outTube b x
    let v := seamWall F outN outTube Γ b x
    have hu : u= -b/16 := by dsimp [u,seamTop]; rw [height]; dsimp [n]; ring
    have margin : c*b≤b/32 := by linarith [mul_le_mul_of_nonneg_right H.hc1 hb.le]
    have rnon : roundedTrench F outN outTube Γ b c x ≤ 0 ↔ v≤0 := by
      change smoothMax (c*b) u v ≤ 0 ↔ v≤0
      have pos := mul_pos H.hc0 hb
      refine ⟨(le_smoothMax_right pos _ _).trans,fun hv => ?_⟩
      by_cases h : u+c*b≤v
      · rwa [smoothMax_of_ge pos h]
      · by_cases k : v+c*b≤u
        · rw [smoothMax_of_le pos k]; linarith
        · exact (smoothMax_le_add pos (by linarith : u≤v+c*b)).trans (by linarith)
    change x∈_ ↔ _
    rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H inside,wholeTrench_le_zero_iff,
      mem_attachingBase_iff_distance F i ν hs tube j (by positivity) (by linarith) (by norm_num) q,scale]
    have own : (∀ k, roundedTrench F outN outTube (F.boundaryMap '' rim i k) b c x≤0) ↔ v≤0 := by
      refine ⟨fun h => rnon.mp (h j),fun hv k => ?_⟩
      by_cases eq : k=j
      · exact eq ▸ rnon.mpr hv
      · have e : k= !j := by cases k <;> cases j <;> simp_all
        rw [e,roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 far]
        change u≤0
        linarith
    rw [own,and_iff_right hq]
    dsimp [v,seamWall,trenchFunction]
    rw [height,div_le_iff₀ hb]
    dsimp [n,x,Γ]
    constructor <;> intro h <;> nlinarith
  unfold attachingDisk
  rw [scale]
  ext x
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,ht⟩
    exact ⟨q,(point q hq).mp ht,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq.1,rfl⟩,(point q hq.1).mpr hq⟩

/-- Both cap-side slices of the original tube are smooth closed disks. -/
theorem smooth_tube_cut {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool) :
    ∃ R>0, ∃ e : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ e ∧ Injective e ∧ (∀ v, Injective (fderiv ℝ e v)) ∧
      e '' closedBall 0 R = (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩
        roundedTubeBody F i ν hs tube b c := by
  rw [tube_cut_eq_disk F i ν hs tube H j]
  have hb := H.hb
  have hbs := H.hbs
  exact exists_smooth_disk_attachingDisk F i ν hs tube H.curv H.dim j (H.reach j)
    (by positivity) (by linarith) (by norm_num) (by norm_num)

/-- At the boundary of the cut, the two roundings coincide with the
unrounded wall on an ambient neighborhood. Its equation on the cutting
hypersurface is a regular squared-distance level. -/
theorem tube_cut_regular {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
    (v : normalHyperplane (capAxis i j))
    (edge : raisedRimDistanceSq F i ν hs tube j (7*b/8) v = b^2/4) :
    let Γ := F.boundaryMap '' rim i j
    let x := attachingChart F i ν hs tube j (7*b/8) v
    (∀ᶠ y in 𝓝 x, roundedTrench F outN outTube Γ b c y = seamWall F outN outTube Γ b y ∧
      reentrantTrench F outN outTube Γ b c y = seamWall F outN outTube Γ b y) ∧
    fderiv ℝ (raisedRimDistanceSq F i ν hs tube j (7*b/8)) v ≠ 0 := by
  intro Γ x
  have hb := H.hb
  have bs := H.hbs
  have hscale : 0<7*b/8 := by positivity
  have hsmall : 7*b/8≤s/4 := by linarith
  refine ⟨?_,fderiv_raisedRimDistanceSq_ne_zero F i ν hs tube H.curv j (H.reach j)
    hscale hsmall H.dim (c:=11/784) (by norm_num) (by rw [edge]; nlinarith [sq_pos_of_pos hb])
    (by rw [edge]; ring_nf; exact le_rfl)⟩
  let q := inverseStereoSphere (capAxis i j) (capAxis_norm i j) v
  let n := (7*b/8)/2
  have hn : 0<n := by dsimp [n]; positivity
  have hns : n<s := by dsimp [n]; linarith
  have hheight : F.signedNormalHeight outN outTube x=n :=
    F.signedNormalHeight_normalTube outN outTube q n (by rwa [abs_of_pos hn])
  have near : dist x (F.boundaryMap q)=n := (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos hn)
  have inside : x∈thickening s (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨_,mem_range_self _,near ▸ hns⟩
  let U := seamTop F outN outTube b
  let V := seamWall F outN outTube Γ b
  have ux : U x = -b/16 := by dsimp [U,seamTop]; rw [hheight]; dsimp [n]; ring
  change infDist x Γ ^ 2 = _ at edge
  have vx : V x=0 := by
    dsimp only [V,seamWall,trenchFunction]
    rw [edge,hheight]
    dsimp [n]
    ring
  obtain ⟨contU,contV⟩ := continuousAt_seam F i ν hs tube H j inside
  have margin : c*b≤b/32 := by linarith [mul_le_mul_of_nonneg_right H.hc1 hb.le]
  have low : U x+c*b<V x := by rw [ux,vx]; linarith
  have high : V x+c*b < -U x := by rw [ux,vx]; linarith
  filter_upwards [((contU.add continuousAt_const).eventually_lt contV low),
    ((contV.add continuousAt_const).eventually_lt contU.neg high)] with y lo hi
  exact ⟨roundedTrench_eq_seamWall F outN outTube hb H.hc0 lo.le,
    reentrantTrench_eq_seamWall F outN outTube hb H.hc0 hi.le⟩

/-- The cutting height is separated from both physical gluing cores by
at least 3b/64. Thus even at a crossing, the cut is on the tube sheet. -/
theorem tube_cut_clear_of_cores {b : ℝ} (hb : 0<b) (bs : b≤s/4) (p : Boundary d)
    (k : Bool) {z : Ambient d} (hz : z∈windowCore F i ν hs tube k b) :
    3*b/64 ≤ dist (F.outerBoundaryMap ν hs tube (7*b/16) p) z := by
  let x := F.outerBoundaryMap ν hs tube (7*b/16) p
  have hx : infDist x (range F.boundaryMap)=7*b/16 :=
    (F.toImmersedRegion.normalTube_infDist outN outTube p (7*b/16)
      (by rw [abs_of_pos (by positivity)]; linarith)).trans (abs_of_pos (by positivity))
  obtain ⟨_,q,_,n,hn,hz',height⟩ := faceWindow_foot F i ν hs tube k hb
    (windowCore_subset_faceWindow F i ν hs tube k hb hz)
  have strip := hz.2.1
  rw [seamTop,height] at strip
  have lower := (abs_le.mp strip).1
  have pos : 0<n := by linarith
  have ez : infDist z (range F.boundaryMap)=n := hz' ▸
    (F.toImmersedRegion.normalTube_infDist outN outTube q n hn).trans (abs_of_pos pos)
  have h := infDist_le_infDist_add_dist (s:=range F.boundaryMap) (x:=z) (y:=x)
  rw [hx,ez,dist_comm z x] at h
  change 3*b/64≤dist x z
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smooth_tube_cut
