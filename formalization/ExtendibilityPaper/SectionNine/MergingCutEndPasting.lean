import ExtendibilityPaper.SectionNine.MergingCutEndWindow

/-! Paste the local shear to the original smooth defining function of each
inner filling. On a moving zero the cutoff is locally one, or the level
agrees locally with the original flat face. -/
noncomputable section
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

private theorem zero_cases {b ε ρ t k f u v : ℝ} (he : 0<ε) (small : ε≤b/128)
    (noise : ρ≤b/2/16384) (t1 : t∈Icc 0 1) (k1 : k∈Icc 0 1) (err : |f-u|≤ρ)
    (zero : f+k*(u+t*cutEndIndent ε (b/16) (u+v)-f)=0) :
    (|u|≤b/12 ∧ v≤b/40) ∨ (|u|<b/32 ∧ ε<u+v) := by
  let h := cutEndIndent ε (b/16) (u+v)
  have bh : h∈Icc 0 (b/16) := cutEndIndent_mem he (by linarith) _
  have kt : k*t∈Icc 0 1 := ⟨mul_nonneg k1.1 t1.1,(mul_le_mul_of_nonneg_left t1.2 k1.1).trans (by simpa using k1.2)⟩
  have e : |(1-k)*(f-u)|≤ρ := by
    rw [abs_mul,abs_of_nonneg (by linarith [k1.2] : 0≤1-k)]
    exact ((mul_le_mul_of_nonneg_right (by linarith [k1.1] : 1-k≤1) (abs_nonneg _)).trans_eq (one_mul _)).trans err
  have eq : u+(k*t)*h= -((1-k)*(f-u)) := by change f+k*(u+t*h-f)=0 at zero; linarith only [zero]
  have du := abs_le.mp e
  have low : -b/16-ρ≤u := by linarith [mul_le_mul_of_nonneg_right kt.2 bh.1,bh.2]
  have high : u≤ρ := by linarith [mul_nonneg kt.1 bh.1]
  by_cases side : v≤b/40
  · exact Or.inl ⟨abs_le.mpr ⟨by linarith,by linarith⟩,side⟩
  have off : ε<u+v := by
    by_contra! active
    have cap : h≤smoothMax ε 0 (-(u+v)) := smoothMin_le_right he _ _
    by_cases flat : u+v≤ -ε
    · rw [smoothMax_of_ge he (by linarith)] at cap
      linarith [mul_le_mul_of_nonneg_right kt.2 bh.1]
    · have bound := smoothMax_le_add (u:=0) (v:= -(u+v)) he (by linarith)
      linarith [mul_le_mul_of_nonneg_right kt.2 bh.1]
  have flat : h=0 := (cutEndIndent_plateaus he (by linarith) _).1 off.le
  rw [flat,mul_zero,add_zero] at eq
  exact Or.inr ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,off⟩

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool) (hρ : 0<ρ)
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "S" => cutEndLevel F i ν hs tube j b c
local notation "f" => faceFunction F i j (b/2) ρ (half_pos H.hb) hρ

def endFillingLevel (χ : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :=
  f x-b/2+χ x*(S t x-(f x-b/2))

/-- All conditions on the cutoff are supplied by the two separated
compact and open cap windows. -/
structure EndSelector (χ : Ambient d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ x,χ x∈Icc 0 1
  on_cap : ∀ q∈cap i j, ∀ n : ℝ, |n-b/2|≤b/12 → V (ray (q,n))≤b/40 →
    ∀ᶠ y in 𝓝 (ray (q,n)), χ y=1
  outside : ∀ x∉W, ∀ᶠ y in 𝓝 x, χ y=0

include H in
theorem exists_endSelector :
    IsOpen W ∧ ∃ χ, EndSelector F i ν hs tube (b:=b) j χ := by
  obtain ⟨o,χ,sc,sb,one,zero⟩ := exists_cutEnd_window_selector F i ν hs tube j H.hb H.hbs
  exact ⟨o,χ,sc,sb,one,zero⟩

include H in
theorem endWindow_data {x : Ambient d} (hit : x∈W) (small : ρ≤b/2/16384) :
    x∈thickening s (range F.boundaryMap) ∧ |U x|<b/10 ∧ |(f x-b/2)-U x|≤ρ ∧
      (|U x|≤b/32 → f x-b/2=U x) := by
  obtain ⟨q,hq,n,hn,rfl,wall⟩ := hit
  have hb := H.hb
  have bs := H.hbs
  have npos : 0<n := by linarith [(abs_lt.mp hn).1]
  have ns : |n|<s := by rw [abs_of_pos npos]; linarith [(abs_lt.mp hn).2]
  have eq : U (ray (q,n))=n-b/2 := congrArg (fun v : ℝ => v-b/2) (F.signedNormalHeight_normalTube outN outTube q n ns)
  have dist := (infDist_normalTube_capImage F i j outN outTube (interior_subset hq) ns).trans (abs_of_pos npos)
  have err := abs_faceFunction_sub_le F i j (b/2) ρ (half_pos hb) hρ (ray (q,n))
  rw [dist] at err
  rw [eq]
  refine ⟨mem_thickening_iff.mpr ⟨_,mem_range_self _,(F.toImmersedRegion.normalTube_dist outN q n).trans_lt ns⟩,hn,?_,?_⟩
  · rwa [sub_sub_sub_cancel_right]
  · intro narrow
    exact congrArg (fun z : ℝ => z-b/2)
      (faceFunction_near_wall F i ν hs tube H.dim j hb bs hρ small (interior_subset hq) narrow wall.le).1

include H hs tube in
private theorem face_regular (small : ρ≤b/2/16384) :
    ContDiff ℝ ∞ f ∧ ∀ x, f x=b/2 → fderiv ℝ f x≠0 := by
  let w := b/2
  have hb := H.hb
  have hws : w≤s/8 := by dsimp [w]; linarith [H.hbs]
  have hw := half_pos hb
  have reach := cap_reach F i (show F.IsTameBoundary s from ⟨hs,ν,H.curv,tube⟩) j (H.reach j)
  have hχ := contDiff_faceCutoff F i j w ρ hw hρ
  have h0 := faceCutoff_nonneg F i j w ρ hw hρ
  have h1 := faceCutoff_le_one F i j w ρ hw hρ
  have hL := norm_fderiv_faceCutoff_le F i j w ρ hw hρ
  have hρL : ρ*(544/w)≤1/4 := by rw [←mul_div_assoc,div_le_iff₀ hw]; linarith
  have op := isOpen_exactRegion F i j s
  have supp := tsupport_faceCutoff_subset F i j w ρ hw hρ hws small
  have hd := contDiffOn_infDist_capImage F i j ν H.curv tube
  refine ⟨contDiff_blend _ ρ hρ hχ op supp hd,?_⟩
  intro x eq zero
  have grad : (3/16 : ℝ)≤ ‖fderiv ℝ f x‖ :=
    norm_fderiv_blend_ge (isCompact_capImage F i j) s reach hw hws hρ small hχ h0 h1 hL hρL op supp hd eq
  rw [zero,norm_zero] at grad
  norm_num at grad

include H in
theorem endFillingLevel_smooth {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) (hc : c≤1/128) :
    ContDiff ℝ ∞ (Function.uncurry (endFillingLevel F i ν hs tube H j hρ χ)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  have sf := (face_regular F i ν hs tube H j hρ small).1
  have base : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient d => f z.2-b/2) (t,x) :=
    (sf.comp contDiff_snd).contDiffAt.sub contDiffAt_const
  by_cases hit : x∈W
  · have wd := endWindow_data F i ν hs tube H j hρ hit small
    have sc := cutEndLevel_smooth F i ν hs tube H j hc t wd.1 wd.2.1.le
    exact base.add ((mask.smooth.comp contDiff_snd).contDiffAt.mul (sc.sub base))
  · apply base.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (t,x)).eventually (mask.outside x hit)] with z hz
    simp [Function.uncurry,endFillingLevel,hz]

include H in
theorem endFillingLevel_regular {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) (hc : c≤1/128) {t : ℝ} (ht : t∈Icc 0 1) {x : Ambient d}
    (level : endFillingLevel F i ν hs tube H j hρ χ t x=0) :
    fderiv ℝ (endFillingLevel F i ν hs tube H j hρ χ t) x≠0 := by
  let G := endFillingLevel F i ν hs tube H j hρ χ t
  let g := fun y => f y-b/2
  have hb := H.hb
  have sr := face_regular F i ν hs tube H j hρ small
  have fromBase (germ : G=ᶠ[𝓝 x] g) : fderiv ℝ G x≠0 := by
    rw [germ.fderiv_eq,((sr.1.differentiable (by simp) x).hasFDerivAt.sub_const _).fderiv]
    apply sr.2
    exact sub_eq_zero.mp (germ.self_of_nhds.symm.trans level)
  by_cases hit : x∈W
  · have wd := endWindow_data F i ν hs tube H j hρ hit small
    have op := (exists_endSelector F i ν hs tube H j).1
    have hc' : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
    rcases zero_cases (mul_pos H.hc0 hb) hc' small ht (mask.bound x) wd.2.2.1 level with both|flat
    · obtain ⟨q,hq,n,hn,rfl,_⟩ := hit
      have ns : |n|<s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1,H.hbs],by linarith [(abs_lt.mp hn).2,H.hbs]⟩
      have eq : U (ray (q,n))=n-b/2 := congrArg (fun z : ℝ => z-b/2) (F.signedNormalHeight_normalTube outN outTube q n ns)
      have one := mask.on_cap q (interior_subset hq) n (eq ▸ both.1) both.2
      have germ : G=ᶠ[𝓝 (ray (q,n))] S t := by
        filter_upwards [one] with y hy
        dsimp [G,endFillingLevel]; rw [hy]; ring
      rw [germ.fderiv_eq]
      exact cutEndLevel_regular F i ν hs tube H j hc ht wd.1 (germ.self_of_nhds ▸ level)
    · apply fromBase
      have con := continuousAt_seam F i ν hs tube H j wd.1
      filter_upwards [op.mem_nhds hit,con.1.abs.eventually (gt_mem_nhds flat.1),
        (con.1.add con.2).eventually (lt_mem_nhds flat.2)] with y hy narrow off
      change c*b<U y+V y at off
      have plate := (cutEndIndent_plateaus (mul_pos H.hc0 hb) (by linarith : c*b≤b/16) _).1 off.le
      have base := (endWindow_data F i ν hs tube H j hρ hy small).2.2.2 narrow.le
      change f y-b/2+χ y*(U y+t*cutEndIndent (c*b) (b/16) (U y+V y)-(f y-b/2))=f y-b/2
      rw [base,plate]; ring
  · apply fromBase
    filter_upwards [mask.outside x hit] with y hy
    simp [G,g,endFillingLevel,hy]

private theorem same_superlevel {a z k : ℝ} (hk : k∈Icc 0 1)
    (zeros : ∀ r∈Icc (0:ℝ) 1, a+r*(z-a)=0 → a=z) : 0≤a+k*(z-a) ↔ 0≤z := by
  let h := fun r : ℝ => a+r*(z-a)
  have cont : Continuous h := continuous_const.add (continuous_id.mul continuous_const)
  have one : h 1=z := by dsimp [h]; ring
  by_cases eq : a=z
  · rw [eq,sub_self,mul_zero,add_zero]
  have no {r} (hr : r∈Icc (0:ℝ) 1) (hrz : h r=0) : False := eq (zeros r hr hrz)
  constructor
  · intro left
    by_contra! right
    obtain ⟨r,hr,hit⟩ := intermediate_value_Icc' hk.2 cont.continuousOn
      (show 0∈Icc (h 1) (h k) from ⟨one ▸ right.le,left⟩)
    exact no ⟨hk.1.trans hr.1,hr.2⟩ hit
  · intro right
    by_contra! left
    obtain ⟨r,hr,hit⟩ := intermediate_value_Icc hk.2 cont.continuousOn
      (show 0∈Icc (h k) (h 1) from ⟨left.le,one ▸ right⟩)
    exact no ⟨hk.1.trans hr.1,hr.2⟩ hit

include H in
/-- Over the window the pasted superlevel is exactly the physical
superlevel of the planar shear, even in the transition of the cutoff. -/
theorem endFilling_superlevel_on_window {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) (hc : c≤1/128) {t : ℝ} (ht : t∈Icc 0 1) {x : Ambient d} (hit : x∈W) :
    0≤endFillingLevel F i ν hs tube H j hρ χ t x ↔ 0≤S t x := by
  by_cases one : χ x=1
  · simp [endFillingLevel,one]
  have wd := endWindow_data F i ν hs tube H j hρ hit small
  have hb := H.hb
  have hc' : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  apply same_superlevel (mask.bound x)
  intro k hk level
  rcases zero_cases (mul_pos H.hc0 hb) hc' small ht hk wd.2.2.1 level with both|flat
  · obtain ⟨q,hq,n,hn,rfl,_⟩ := hit
    have ns : |n|<s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1,H.hbs],by linarith [(abs_lt.mp hn).2,H.hbs]⟩
    have eq : U (ray (q,n))=n-b/2 := congrArg (fun z : ℝ => z-b/2) (F.signedNormalHeight_normalTube outN outTube q n ns)
    exact (one ((mask.on_cap q (interior_subset hq) n (eq ▸ both.1) both.2).self_of_nhds)).elim
  · have off : c*b<U x+V x := flat.2
    have plate := (cutEndIndent_plateaus (mul_pos H.hc0 hb) (by linarith : c*b≤b/16) _).1 off.le
    change f x-b/2=U x+t*cutEndIndent (c*b) (b/16) (U x+V x)
    rw [wd.2.2.2 flat.1.le,plate,mul_zero,add_zero]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.endFillingLevel_regular
