import ExtendibilityPaper.SectionNine.MergingCutCapSelection

/-! Smoothly lower the two cap-side faces of the rounded tube while leaving
the intervening band in place. The moving corner uses the same planar
rounding as the original tube. -/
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
local notation "U" => seamTop F outN outTube
local notation "V" => fun j => seamWall F outN outTube (F.boundaryMap '' rim i j)

/-- The two constraints at an arbitrary physical displacement of the top. -/
def loweredWall (b c : ℝ) (a : Ambient d → ℝ) (j : Bool) (y : Ambient d) :=
  smoothMax (c*b) (U b y+a y) (V j b y)

def loweredTop (b c : ℝ) (a : Ambient d → ℝ) (y : Ambient d) :=
  max (loweredWall F i ν hs tube b c a false y) (loweredWall F i ν hs tube b c a true y)

theorem loweredTop_zero (b c : ℝ) :
    loweredTop F i ν hs tube b c (fun _ => 0)=wholeTrench F i ν hs tube b c := by
  funext y
  simp [loweredTop,loweredWall,wholeTrench,roundedTrench]

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H in
private theorem far_wall {a : Ambient d → ℝ} (j : Bool) {y : Ambient d}
    (small : -(b/32)≤a y) (far : 5*b/8≤ infDist y (F.boundaryMap '' rim i j)) :
    loweredWall F i ν hs tube b c a j y=U b y+a y := by
  apply smoothMax_of_le (mul_pos H.hc0 H.hb)
  have hb := H.hb
  have sq := mul_self_le_mul_self (by positivity : 0≤5*b/8) far
  change seamWall F outN outTube (F.boundaryMap '' rim i j) b y+c*b ≤ U b y+a y
  rw [seamWall,seamTop,trenchFunction,div_add' _ _ _ hb.ne',div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right H.hc1 (sq_nonneg b),mul_le_mul_of_nonneg_right small hb.le]

include H in
theorem loweredTop_eq_of_near {a : Ambient d → ℝ} (j : Bool) {y : Ambient d}
    (small : -(b/32)≤a y) (near : infDist y (F.boundaryMap '' rim i j)<3*b/4) :
    loweredTop F i ν hs tube b c a y = loweredWall F i ν hs tube b c a j y := by
  have other := far_wall F i ν hs tube H (!j) small (far_other_rim F i ν H near)
  have left : U b y+a y≤loweredWall F i ν hs tube b c a j y :=
    le_smoothMax_left (mul_pos H.hc0 H.hb) _ _
  unfold loweredTop
  cases j
  · rw [Bool.not_false] at other
    exact max_eq_left (other ▸ left)
  · rw [Bool.not_true] at other
    exact max_eq_right (other ▸ left)

include H in
theorem loweredTop_eq_of_far {a : Ambient d → ℝ} {y : Ambient d} (small : -(b/32)≤a y)
    (far : ∀ j,5*b/8≤ infDist y (F.boundaryMap '' rim i j)) :
    loweredTop F i ν hs tube b c a y=U b y+a y := by
  rw [loweredTop,far_wall F i ν hs tube H false small (far false),far_wall F i ν hs tube H true small (far true),max_self]

include H in
/-- Joint smoothness on the normal tube includes a parameter neighborhood
of the unshifted body. -/
theorem lowering_smooth (χ : Ambient d → ℝ) (sc : ContDiff ℝ ∞ χ) (bound : ∀ y,χ y∈Icc 0 1)
    {t : ℝ} (param : -(b/32)<t) {y : Ambient d} (hy : y∈thickening s (range F.boundaryMap)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => loweredTop F i ν hs tube b c
      (fun w => z.1*χ w) z.2) (t,y) := by
  have hb := H.hb
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have base : ContDiffAt ℝ ∞ (U b) y := (F.contDiffAt_signedNormalHeight outN outTube curv hy).sub (g:=fun _ => b/2) contDiffAt_const
  have sbase : ContDiffAt ℝ ∞ ((U b) ∘ (Prod.snd : ℝ × Ambient d → Ambient d)) (t,y) :=
    ContDiffAt.comp (g:=U b) (f:=Prod.snd) (t,y) base contDiffAt_snd
  have st : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => U b z.2+z.1*χ z.2) (t,y) :=
    sbase.add (contDiffAt_fst.mul (sc.comp contDiff_snd).contDiffAt)
  have lo : ∀ᶠ z : ℝ × Ambient d in 𝓝 (t,y), -(b/32)≤z.1*χ z.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds param)] with z hz
    by_cases h : 0≤z.1
    · linarith [mul_nonneg h (bound z.2).1]
    · linarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (bound z.2).2)]
  rcases near_or_far F i hb y with ⟨j,hj⟩|hf
  · have near := mem_rim_tube_of_near F i ν H hj
    have sw := (contDiffOn_trenchFunction_rim F outN outTube i j curv hs (H.reach j) b).contDiffAt
      (isOpen_thickening.mem_nhds near)
    have v : ContDiffAt ℝ ∞ (V j b) y := (contDiffAt_const.sub sw).div_const b
    apply ((contDiff_smoothMax (c*b)).contDiffAt.comp (t,y)
      (st.prodMk (v.comp (t,y) contDiffAt_snd))).congr_of_eventuallyEq
    filter_upwards [lo,((continuous_infDist_pt _).comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds hj)] with z low near'
    exact loweredTop_eq_of_near F i ν hs tube H j low near'
  · apply st.congr_of_eventuallyEq
    have far (j : Bool) : ∀ᶠ z : ℝ × Ambient d in 𝓝 (t,y),5*b/8 < infDist z.2 (F.boundaryMap '' rim i j) :=
      ((continuous_infDist_pt _).comp continuous_snd).continuousAt.eventually (lt_mem_nhds (hf j))
    filter_upwards [lo,far false,far true] with z low left right
    exact loweredTop_eq_of_far F i ν hs tube H low (fun j => by cases j <;> first | exact left.le | exact right.le)

/-- The selector is locally constant wherever the top can move through a
zero of the defining function. -/
def SelectsCutCaps (b : ℝ) (χ : Ambient d → ℝ) : Prop :=
  ∀ (p : Boundary d) (n : ℝ), |n-b/2|≤b/12 →
    (∀ j,V j b (F.outerBoundaryMap ν hs tube n p)≤b/32) →
    ((∃ j,p∈cap i j) → ∀ᶠ y in 𝓝 (F.outerBoundaryMap ν hs tube n p),χ y=1) ∧
    (p∈band i → ∀ᶠ y in 𝓝 (F.outerBoundaryMap ν hs tube n p),χ y=0)

include H in
private theorem locally_constant_on_cut {χ : Ambient d → ℝ} (sel : SelectsCutCaps F i ν hs tube b χ)
    {x : Ambient d} (hx : x∈thickening s (range F.boundaryMap))
    (top : |U b x|≤b/12) (walls : ∀ j,V j b x≤0) : ∀ᶠ y in 𝓝 x, χ y=χ x := by
  let p := F.toImmersedRegion.normalTubeCoordinates outN outTube ⟨x,hx⟩
  have eq : F.outerBoundaryMap ν hs tube p.val.2 p.val.1=x :=
    F.toImmersedRegion.normalTubeCoordinates_right outN outTube _
  have height := F.signedNormalHeight_eq_coordinate outN outTube hx
  change F.signedNormalHeight outN outTube x=p.val.2 at height
  change |F.signedNormalHeight outN outTube x-b/2|≤_ at top
  obtain ⟨caps,bandSide⟩ := sel p.val.1 p.val.2 (height ▸ top)
    (fun j => eq ▸ (walls j).trans (by linarith [H.hb]))
  rw [eq] at caps bandSide
  by_cases h : ∃ j,p.val.1∈cap i j
  · exact (caps h).mono fun _ hy => hy.trans (caps h).self_of_nhds.symm
  · have hit : p.val.1∈band i := fun mem => h (mem.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩))
    exact (bandSide hit).mono fun _ hy => hy.trans (bandSide hit).self_of_nhds.symm

include H in
/-- Throughout the lowering, zero is a regular spatial level. This covers
the moving cap, the stationary wall, and their smooth transition. -/
theorem lowering_regular {χ : Ambient d → ℝ} (sc : ContDiff ℝ ∞ χ) (bound : ∀ y,χ y∈Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) (hc : c≤1/128)
    {t : ℝ} (param : t∈Icc 0 (b/16)) {x : Ambient d} (hx : x∈thickening s (range F.boundaryMap))
    (level : loweredTop F i ν hs tube b c (fun y => t*χ y) x=0) :
    fderiv ℝ (loweredTop F i ν hs tube b c (fun y => t*χ y)) x ≠ 0 := by
  let a := fun y => t*χ y
  let G := loweredTop F i ν hs tube b c a
  let u := U b
  let ε := c*b
  have hb := H.hb
  have pos : 0<ε := mul_pos H.hc0 hb
  have small : ε≤b/128 := by dsimp [ε]; linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have lift (y) : a y∈Icc 0 (b/16) :=
    ⟨mul_nonneg param.1 (bound y).1,(mul_le_of_le_one_right param.1 (bound y).2).trans param.2⟩
  have low (y) : -(b/32)≤a y := by linarith [(lift y).1]
  have act (j) : loweredWall F i ν hs tube b c a j x≤0 := by
    change G x=0 at level
    rw [←level]
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have topNon : u x+a x≤0 := (le_smoothMax_left pos _ _).trans (act false)
  have walls (j) : V j b x≤0 := (le_smoothMax_right pos _ _).trans (act j)
  have freeze (h : |u x|≤b/12) : a=ᶠ[𝓝 x] fun _ => a x :=
    (locally_constant_on_cut F i ν hs tube H sel hx h walls).mono fun _ h => congrArg (t*·) h
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  let N := (outN).map (F.toImmersedRegion.normalTubeCoordinates outN outTube ⟨x,hx⟩).val.1
  have du : HasFDerivAt u (innerSL ℝ N) x := (F.hasFDerivAt_signedNormalHeight outN outTube curv hx).sub_const (b/2)
  have dun : fderiv ℝ u x ≠ 0 := by
    have e : ‖fderiv ℝ u x‖ = 1 := by rw [du.fderiv,innerSL_apply_norm]; exact (outN).norm_one _
    exact fun h => by rw [h,norm_zero] at e; norm_num at e
  have cu : ContinuousAt u x := du.continuousAt
  have ca : Continuous a := continuous_const.mul sc.continuous
  have fromTop (eq : G=ᶠ[𝓝 x] fun y => u y+a y) : fderiv ℝ G x≠0 := by
    have zero : u x+a x=0 := eq.self_of_nhds.symm.trans level
    have keep := freeze (abs_le.mpr ⟨by linarith [(lift x).2],by linarith [(lift x).1]⟩)
    have germ : G=ᶠ[𝓝 x] fun y => u y+a x := eq.trans (keep.mono (fun y hy => congrArg (u y+·) hy))
    rw [germ.fderiv_eq,(du.add_const (a x)).fderiv]
    exact du.fderiv ▸ dun
  rcases near_or_far F i hb x with ⟨j,near⟩|far
  · let v := V j b
    let single := loweredWall F i ν hs tube b c a j
    have germ : G=ᶠ[𝓝 x] single := by
      filter_upwards [(continuous_infDist_pt _).continuousAt.eventually (gt_mem_nhds near)] with y hy
      exact loweredTop_eq_of_near F i ν hs tube H j (low y) hy
    have own : smoothMax ε (u x+a x) (v x)=0 := germ.self_of_nhds.symm.trans level
    have dv : HasFDerivAt v (fderiv ℝ v x) x := by
      have hit := mem_rim_tube_of_near F i ν H near
      have sw := (contDiffOn_trenchFunction_rim F outN outTube i j curv hs (H.reach j) b).contDiffAt
        (isOpen_thickening.mem_nhds hit)
      have sv : ContDiffAt ℝ ∞ v x := (contDiffAt_const.sub sw).div_const b
      exact (sv.differentiableAt (by simp)).hasFDerivAt
    by_cases topWins : v x+ε<u x+a x
    · apply fromTop (germ.trans ?_)
      filter_upwards [(dv.continuousAt.add continuousAt_const).eventually_lt (cu.add ca.continuousAt) topWins] with y h
      exact smoothMax_of_le pos h.le
    by_cases wallWins : u x+a x+ε<v x
    · have old := wholeTrench_eventuallyEq_near F i ν hs tube H near
      have eq : G=ᶠ[𝓝 x] wholeTrench F i ν hs tube b c := by
        filter_upwards [germ,old,((cu.add ca.continuousAt).add continuousAt_const).eventually_lt dv.continuousAt wallWins] with y hg ho hw
        exact hg.trans ((smoothMax_of_ge pos hw.le).trans ((roundedTrench_eq_seamWall F outN outTube hb H.hc0
          (by change u y+a y+ε<v y at hw; linarith [(lift y).1] : u y+c*b≤v y)).symm.trans ho.symm))
      have oldLevel := eq.self_of_nhds.symm.trans level
      have regular := wholeTrench_gradient F i ν hs tube H hx oldLevel
      rw [eq.fderiv_eq]
      intro zero
      rw [zero,norm_zero] at regular
      norm_num at regular
    have vlow := smoothMax_le_add pos (le_of_not_gt topWins)
    change smoothMax ε (u x+a x) (v x)≤v x+ε at vlow
    rw [own] at vlow
    have uv : |u x|≤b/12 := abs_le.mpr ⟨by linarith [le_of_not_gt wallWins,(lift x).2],by linarith [(lift x).1]⟩
    have vv : |v x|≤b/32 := abs_le.mpr ⟨by linarith,by linarith [walls j]⟩
    obtain ⟨_,surj⟩ := cut_wall_submersion F i ν hs tube H j x uv vv
    obtain ⟨w,hw⟩ := surj (1,1)
    change fderiv ℝ (fun y => (u y,v y)) x w=(1,1) at hw
    rw [(du.prodMk dv).fderiv] at hw
    have hdu := congrArg Prod.fst hw
    have hdv := congrArg Prod.snd hw
    have der := hasFDerivAt_smoothMax_comp pos.ne' (du.add_const (a x)) dv
    have frozen : G=ᶠ[𝓝 x] (fun y => smoothMax ε (u y+a x) (v y)) :=
      germ.trans ((freeze uv).mono (fun y h => congrArg (fun α => smoothMax ε (u y+α) (v y)) h))
    rw [frozen.fderiv_eq,der.fderiv]
    intro zero
    have test := DFunLike.congr_fun zero w
    simp only [add_apply,smul_apply,smul_eq_mul,
      zero_apply] at test
    change (innerSL ℝ _ w)=1 at hdu
    change (fderiv ℝ v x) w=1 at hdv
    rw [hdu,hdv] at test
    linarith
  · apply fromTop
    have farAt (j) := (continuous_infDist_pt _).continuousAt.eventually (lt_mem_nhds (far j))
    filter_upwards [farAt false,farAt true] with y hf ht
    exact loweredTop_eq_of_far F i ν hs tube H (low y) (fun j => by cases j <;> first | exact hf.le | exact ht.le)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowering_regular
