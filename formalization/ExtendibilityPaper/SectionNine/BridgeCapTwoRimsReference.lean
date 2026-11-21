import ExtendibilityPaper.SectionNine.BridgeCapTwoRimsCarrier
import ExtendibilityPaper.SectionNine.BridgeCapPhysicalRounding

/-! The reference rounding at the two rims of the capped handle.

`rounded_handle_disk` gives a disk whose section at axial coordinate `t` is
the ball of squared radius `g t * (16 - t^2)`, equal to the capped handle
outside the bands `3 - w < |t| < 3 + w`. This file describes that body in
the transverse half-planes near the two rims, at axial coordinates `3` and
`-3`, from this radial graph alone.

In the half-plane of every unit direction the slice of the reference body
is the region under the graph of the radius. Near each rim the graph is a
smooth arc with axial coordinate `±3 + w s` for `|s| ≤ 2`. Every frontier
point of the slice in the window of that rim lies on the arc, and the arc
lies in the slice. For `1 ≤ |s| ≤ 2` the arc is the raw boundary of the
capped handle: the wall of the handle on one side and the cap sphere on the
other. Off a compact subset of the two windows the reference body is the
capped handle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "T" => Ambient m × ℝ × ℝ

namespace TwoRims
open RimArc

/-- The axial sign of an end. -/
def rimSign (i : Bool) : ℝ := if i then 1 else -1

theorem rimSign_true : rimSign true=1 := rfl
theorem rimSign_false : rimSign false=-1 := rfl

/-- The radius of the raw capped handle at an axial coordinate: the wall of
the handle between the two centers and the cap sphere beyond them. -/
def rawRadius (a : ℝ) : ℝ := if |a|≤3 then 2-(a/3)^2 else Real.sqrt (1-(|a|-3)^2)

/-- The raw boundary of the capped handle near the rim of an end, in the
coordinates of a transverse half-plane, with axial coordinate `±3 + w s`. -/
def rawArc (w : ℝ) (i : Bool) (s : ℝ) : ℝ × ℝ := (3*rimSign i+w*s,rawRadius (3*rimSign i+w*s))

/-- The window of a rim in a transverse half-plane. -/
def box (w : ℝ) (i : Bool) : Set (ℝ × ℝ) :=
  Ioo (3*rimSign i-2*w) (3*rimSign i+2*w) ×ˢ Ioo (1/4:ℝ) 4

/-- The window of a rim in all transverse half-planes. -/
def window (w : ℝ) (i : Bool) : Set T := {x | x.2∈box w i}

/-- The compact part of the window of a rim on which the reference body may
differ from the raw capped handle. -/
def core₀ (w : ℝ) (i : Bool) : Set T :=
  sphere (0:E) 1 ×ˢ (Icc (3*rimSign i-w) (3*rimSign i+w) ×ˢ Icc (1/2:ℝ) 2)

theorem convex_box (w : ℝ) (i : Bool) : Convex ℝ (box w i) :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

omit m in
theorem isOpen_box (w : ℝ) (i : Bool) : IsOpen (box w i) := isOpen_Ioo.prod isOpen_Ioo

theorem isOpen_window (w : ℝ) (i : Bool) : IsOpen (window (m:=m) w i) :=
  (isOpen_box w i).preimage continuous_snd

theorem isCompact_core₀ (w : ℝ) (i : Bool) : IsCompact (core₀ (m:=m) w i) :=
  (isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc)

theorem core₀_subset {w : ℝ} (hw : 0<w) (i : Bool) : core₀ (m:=m) w i⊆window w i := by
  rintro ⟨θ,a,ρ⟩ ⟨-,⟨la,ua⟩,⟨lρ,uρ⟩⟩
  have la' : 3*rimSign i-w≤a := la
  have ua' : a≤3*rimSign i+w := ua
  have lρ' : (1/2:ℝ)≤ρ := lρ
  have uρ' : ρ≤2 := uρ
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Near either rim the unsigned axial coordinate is near three. -/
theorem abs_abs_sub_three (i : Bool) {a r : ℝ} (hr : r≤1) (h : |a-3*rimSign i|≤r) :
    abs (|a|-3)≤r := by
  obtain ⟨l,u⟩ := abs_le.mp h
  cases i
  · rw [rimSign_false] at l u
    rw [abs_of_neg (by linarith : a<0)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [rimSign_true] at l u
    rw [abs_of_pos (by linarith : 0<a)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem window_band {w : ℝ} (small : w≤1/8) (i : Bool) {x : T} (hx : x∈window w i) :
    abs (|x.2.1|-3)<2*w := by
  obtain ⟨⟨l,u⟩,-⟩ := hx
  cases i
  · rw [rimSign_false] at l u
    rw [abs_of_neg (by linarith : x.2.1<0)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · rw [rimSign_true] at l u
    rw [abs_of_pos (by linarith : 0<x.2.1)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- A bump equal to one on `[-5/2,5/2]` and to zero off `(-3,3)`. -/
def clampBump : ContDiffBump (0:ℝ) := ⟨5/2,3,by norm_num,by norm_num⟩

/-- The arc parameter, made bounded off the interval `[-5/2,5/2]`. -/
def clamp (s : ℝ) : ℝ := s*clampBump s

theorem smooth_clamp : ContDiff ℝ ∞ clamp := contDiff_id.mul clampBump.contDiff

theorem clamp_eq {s : ℝ} (hs : |s|≤5/2) : clamp s=s := by
  have one : clampBump s=1 := clampBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hs)
  rw [clamp,one,mul_one]

theorem abs_clamp_le (s : ℝ) : |clamp s|≤3 := by
  by_cases far : 3≤|s|
  · have zero : clampBump s=0 := clampBump.zero_of_le_dist (by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact far)
    rw [clamp,zero,mul_zero,abs_zero]
    norm_num
  · rw [clamp,abs_mul,abs_of_nonneg clampBump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg s) clampBump.le_one).trans (not_le.mp far).le

/-- The axial coordinate along the arc of a rim. -/
def axial (w : ℝ) (i : Bool) (s : ℝ) : ℝ := 3*rimSign i+w*clamp s

theorem axial_eq (w : ℝ) (i : Bool) {s : ℝ} (hs : |s|≤5/2) : axial w i s=3*rimSign i+w*s := by
  rw [axial,clamp_eq hs]

theorem axial_near {w : ℝ} (hw : 0<w) (i : Bool) (s : ℝ) : |axial w i s-3*rimSign i|≤3*w := by
  rw [axial,add_sub_cancel_left,abs_mul,abs_of_pos hw]
  nlinarith [abs_clamp_le s]

/-- The squared radius of the reference body. -/
def refSq (g : ℝ → ℝ) (a : ℝ) : ℝ := g a*(16-a^2)

/-- The arc of the reference body at a rim, in the coordinates of a
transverse half-plane. It does not depend on the direction. -/
def refArc (g : ℝ → ℝ) (w : ℝ) (i : Bool) (y : E × ℝ) : ℝ × ℝ :=
  (axial w i y.2,Real.sqrt (refSq g (axial w i y.2)))

/-- The data of `rounded_handle_disk` for the bands of half-width `w`. -/
structure Reference (m : ℕ) (w : ℝ) where
  body : Set (ℝ × Ambient m)
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  pos : ∀ t, 0<g t
  profile : ∀ (t : ℝ) (y : Ambient m), (t,y)∈body ↔ ‖y‖^2≤g t*(16-t^2)
  raw : ∀ (t : ℝ) (y : Ambient m), (|t|≤3-w ∨ 3+w≤|t|) → ((t,y)∈body ↔ (t,y)∈handleBody m)
  between : ∀ t, 3-w≤|t| → |t|≤3+w → g t*(16-t^2)∈uIcc ((2-(t/3)^2)^2) (1-(|t|-3)^2)

/-- The reference of `rounded_handle_disk`, with its disk chart. -/
theorem exists_reference {w : ℝ} (hw : 0<w) (small : w≤1/8) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P) (A : Reference m w), D '' closedBall 0 1=A.body := by
  obtain ⟨D,g,sg,pos,profile,raw,between⟩ := rounded_handle_disk (m:=m) hw (by linarith)
  exact ⟨D,⟨D '' closedBall 0 1,g,sg,pos,profile,raw,between⟩,rfl⟩

namespace Reference
variable {w : ℝ} (A : Reference m w)

theorem refSq_pos {a : ℝ} (ha : |a|<4) : 0<refSq A.g a := by
  obtain ⟨l,u⟩ := abs_lt.mp ha
  exact mul_pos (A.pos a) (by nlinarith)

theorem refSq_axial_pos (hw : 0<w) (small : w≤1/8) (i : Bool) (s : ℝ) :
    0<refSq A.g (axial w i s) := by
  apply A.refSq_pos
  have h := abs_abs_sub_three i (by linarith : 3*w≤1) (axial_near hw i s)
  linarith [(abs_le.mp h).2]

theorem slice_iff {θ : E} (hθ : ‖θ‖=1) (q : ℝ × ℝ) :
    q∈slice A.body θ ↔ 0<q.2 ∧ q.2^2≤refSq A.g q.1 := by
  change (0<q.2 ∧ (q.1,q.2 • θ)∈A.body) ↔ _
  rw [A.profile,norm_smul,hθ,mul_one,Real.norm_eq_abs,sq_abs]
  rfl

/-- A frontier point of a slice of the reference body lies on the graph of
the radius. -/
theorem frontier_sq {θ : E} (hθ : ‖θ‖=1) {q : ℝ × ℝ} (hq : 0<q.2)
    (fr : q∈frontier (slice A.body θ)) : q.2^2=refSq A.g q.1 := by
  have cont : Continuous (fun p : ℝ × ℝ => refSq A.g p.1) :=
    (A.smooth.continuous.comp continuous_fst).mul (continuous_const.sub (continuous_fst.pow 2))
  have csq : Continuous (fun p : ℝ × ℝ => p.2^2) := continuous_snd.pow 2
  rcases lt_trichotomy (q.2^2) (refSq A.g q.1) with lt|eq|gt
  · exfalso
    have openU : IsOpen {p : ℝ × ℝ | 0<p.2 ∧ p.2^2<refSq A.g p.1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt csq cont)
    have sub : {p : ℝ × ℝ | 0<p.2 ∧ p.2^2<refSq A.g p.1}⊆slice A.body θ :=
      fun p hp => (A.slice_iff hθ p).mpr ⟨hp.1,hp.2.le⟩
    exact fr.2 (interior_maximal sub openU ⟨hq,lt⟩)
  · exact eq
  · exfalso
    have openU : IsOpen {p : ℝ × ℝ | refSq A.g p.1<p.2^2} := isOpen_lt cont csq
    obtain ⟨p,hpU,hpS⟩ := mem_closure_iff.mp fr.1 _ openU gt
    exact (not_le.mpr hpU) ((A.slice_iff hθ p).mp hpS).2

/-- The reference arc lies in the slice of the reference body. -/
theorem refArc_mem (hw : 0<w) (small : w≤1/8) {θ : E} (hθ : ‖θ‖=1) (i : Bool) (s : ℝ) :
    refArc A.g w i (θ,s)∈slice A.body θ := by
  rw [A.slice_iff hθ]
  have pos := A.refSq_axial_pos hw small i s
  change 0<Real.sqrt (refSq A.g (axial w i s)) ∧
    Real.sqrt (refSq A.g (axial w i s))^2≤refSq A.g (axial w i s)
  exact ⟨Real.sqrt_pos.mpr pos,(Real.sq_sqrt pos.le).le⟩

/-- Every frontier point of a slice of the reference body in the window of
a rim lies on the reference arc of that rim. -/
theorem coverage (hw : 0<w) {θ : E} (hθ : ‖θ‖=1) (i : Bool) {q : ℝ × ℝ} (hq : q∈box w i)
    (fr : q∈frontier (slice A.body θ)) : ∃ s∈Icc (-2:ℝ) 2, refArc A.g w i (θ,s)=q := by
  obtain ⟨⟨la,ua⟩,⟨lρ,uρ⟩⟩ := hq
  have sq := A.frontier_sq hθ (by linarith) fr
  have hs : (q.1-3*rimSign i)/w∈Icc (-2:ℝ) 2 :=
    ⟨by rw [le_div_iff₀ hw]; linarith,by rw [div_le_iff₀ hw]; linarith⟩
  have ax : axial w i ((q.1-3*rimSign i)/w)=q.1 := by
    rw [axial_eq w i (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩),
      mul_div_cancel₀ _ hw.ne']
    ring
  refine ⟨_,hs,Prod.ext ax ?_⟩
  change Real.sqrt (refSq A.g (axial w i ((q.1-3*rimSign i)/w)))=q.2
  rw [ax,←sq,Real.sqrt_sq (by linarith)]

theorem smooth_refArc (hw : 0<w) (small : w≤1/8) (i : Bool) :
    ContDiff ℝ ∞ (refArc (m:=m) A.g w i) := by
  have sa : ContDiff ℝ ∞ (fun y : E × ℝ => axial w i y.2) :=
    contDiff_const.add (contDiff_const.mul (smooth_clamp.comp contDiff_snd))
  have sq : ContDiff ℝ ∞ (fun y : E × ℝ => refSq A.g (axial w i y.2)) :=
    (A.smooth.comp sa).mul (contDiff_const.sub (sa.pow 2))
  exact sa.prodMk (sq.sqrt fun y => (A.refSq_axial_pos hw small i y.2).ne')

/-- The reference arc has axial speed `w`. -/
theorem refArc_speed (hw : 0<w) (small : w≤1/8) (i : Bool) (θ : E) {s : ℝ}
    (hs : s∈Icc (-2:ℝ) 2) : (fderiv ℝ (refArc A.g w i) (θ,s) (0,1)).1=w := by
  have inner : HasDerivAt (fun r : ℝ => ((θ,r) : E × ℝ)) (0,1) s :=
    (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
  have d := ((A.smooth_refArc hw small i).differentiable (by simp) (θ,s)).hasFDerivAt.comp_hasDerivAt
    s inner
  have first := (hasFDerivAt_fst (𝕜:=ℝ) (p:=refArc A.g w i (θ,s))).comp_hasDerivAt s d
  have direct : HasDerivAt (fun r : ℝ => axial w i r) w s := by
    have lin : HasDerivAt (fun r : ℝ => 3*rimSign i+w*r) w s := by
      simpa using ((hasDerivAt_id s).const_mul w).const_add (3*rimSign i)
    apply lin.congr_of_eventuallyEq
    have nb : Ioo (-(5/2):ℝ) (5/2)∈𝓝 s := Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    filter_upwards [nb] with r hr
    exact axial_eq w i (abs_le.mpr ⟨hr.1.le,hr.2.le⟩)
  exact first.unique direct

/-- In a band the squared radius of the reference body is between one
quarter and four. -/
theorem ref_bounds (small : w≤1/8) {a : ℝ} (h : abs (|a|-3)≤w) :
    1/4≤refSq A.g a ∧ refSq A.g a≤4 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have mem := A.between a (by linarith) (by linarith)
  have sqa : a^2=|a|^2 := (sq_abs a).symm
  have nonneg := abs_nonneg a
  have lo : 9/10≤2-(a/3)^2 := by nlinarith
  have hi : 2-(a/3)^2≤11/10 := by nlinarith
  have wall₁ : 1/4≤(2-(a/3)^2)^2 := by nlinarith
  have wall₂ : (2-(a/3)^2)^2≤4 := by nlinarith
  have cap₁ : 1/4≤1-(|a|-3)^2 := by nlinarith
  have cap₂ : 1-(|a|-3)^2≤4 := by nlinarith [sq_nonneg (|a|-3)]
  change 1/4≤A.g a*(16-a^2) ∧ A.g a*(16-a^2)≤4
  rcases mem_uIcc.mp mem with ⟨p,q⟩|⟨p,q⟩ <;> constructor <;> linarith

/-- The moving part of the reference arc lies in the window of its rim. -/
theorem refArc_box (hw : 0<w) (small : w≤1/8) (i : Bool) (θ : E) {s : ℝ}
    (hs : s∈Icc (-1:ℝ) 1) : refArc A.g w i (θ,s)∈box w i := by
  have ax := axial_eq w i (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |s|≤5/2)
  have near : |axial w i s-3*rimSign i|≤w := by
    rw [ax,add_sub_cancel_left,abs_mul,abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.mpr hs)
  obtain ⟨lo,hi⟩ := A.ref_bounds small (abs_abs_sub_three i (by linarith) near)
  obtain ⟨l,u⟩ := abs_le.mp near
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change 3*rimSign i-2*w<axial w i s
    linarith
  · change axial w i s<3*rimSign i+2*w
    linarith
  · change (1/4:ℝ)<Real.sqrt (refSq A.g (axial w i s))
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  · change Real.sqrt (refSq A.g (axial w i s))<4
    rw [Real.sqrt_lt' (by norm_num)]
    linarith

omit m in
theorem rawRadius_nonneg (a : ℝ) : 0≤rawRadius a := by
  unfold rawRadius
  split_ifs with h
  · obtain ⟨l,u⟩ := abs_le.mp h
    nlinarith
  · exact Real.sqrt_nonneg _

/-- The capped handle is the region under the graph of the raw radius. -/
theorem handle_iff {a : ℝ} (ha : |a|≤4) (y : E) : (a,y)∈handleBody m ↔ ‖y‖≤rawRadius a := by
  rw [handleBody_slice]
  unfold rawRadius
  split_ifs with h
  · rfl
  · have far : 3 < |a| := not_le.mp h
    have inner : 0≤1-(|a|-3)^2 := by nlinarith
    rw [Real.le_sqrt (norm_nonneg y) inner]
    constructor <;> intro k <;> linarith

/-- Where the reference body is the capped handle its radius is the raw
radius. -/
theorem sqrt_refSq_eq_raw {θ₀ : E} (hθ₀ : ‖θ₀‖=1) {a : ℝ} (ha : |a|<4)
    (far : |a|≤3-w ∨ 3+w≤|a|) : Real.sqrt (refSq A.g a)=rawRadius a := by
  have pos := (A.refSq_pos ha).le
  have key (y : E) : ‖y‖^2≤refSq A.g a ↔ ‖y‖≤rawRadius a :=
    (A.profile a y).symm.trans ((A.raw a y far).trans (handle_iff ha.le y))
  have hr := rawRadius_nonneg a
  have scaled (c : ℝ) (hc : 0≤c) : ‖c • θ₀‖=c := by
    rw [norm_smul,hθ₀,mul_one,Real.norm_of_nonneg hc]
  have one : rawRadius a^2≤refSq A.g a := by
    have h := (key (rawRadius a • θ₀)).mpr (by rw [scaled _ hr])
    rwa [scaled _ hr] at h
  have two : Real.sqrt (refSq A.g a)≤rawRadius a := by
    have h := (key (Real.sqrt (refSq A.g a) • θ₀)).mp (by
      rw [scaled _ (Real.sqrt_nonneg _),Real.sq_sqrt pos])
    rwa [scaled _ (Real.sqrt_nonneg _)] at h
  exact le_antisymm two ((Real.le_sqrt hr pos).mpr one)

/-- In the two end collars the reference arc is the raw boundary of the
capped handle. -/
theorem refArc_collar (hw : 0<w) (small : w≤1/8) {θ₀ : E} (hθ₀ : ‖θ₀‖=1) (i : Bool) (θ : E)
    {s : ℝ} (hs : s∈Icc (-2:ℝ) 2) (far : 1≤|s|) : refArc A.g w i (θ,s)=rawArc w i s := by
  have ax := axial_eq w i (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |s|≤5/2)
  have range : |axial w i s|<4 := by
    have h := abs_abs_sub_three i (by linarith : 3*w≤1) (axial_near hw i s)
    linarith [(abs_le.mp h).2]
  have away : |axial w i s|≤3-w ∨ 3+w≤|axial w i s| := by
    rw [ax]
    obtain ⟨l,u⟩ := hs
    rcases le_abs.mp far with up|down
    · have step : w≤w*s := by nlinarith
      cases i
      · rw [rimSign_false,abs_of_neg (by nlinarith : 3*(-1)+w*s<0)]
        left
        linarith
      · rw [rimSign_true,abs_of_pos (by nlinarith : 0<3*1+w*s)]
        right
        linarith
    · have step : w*s≤-w := by nlinarith
      cases i
      · rw [rimSign_false,abs_of_neg (by nlinarith : 3*(-1)+w*s<0)]
        right
        linarith
      · rw [rimSign_true,abs_of_pos (by nlinarith : 0<3*1+w*s)]
        left
        linarith
  have radius := A.sqrt_refSq_eq_raw hθ₀ range away
  change (axial w i s,Real.sqrt (refSq A.g (axial w i s)))=
    (3*rimSign i+w*s,rawRadius (3*rimSign i+w*s))
  rw [radius,ax]

/-- Off the compact cores of the two windows the reference body is the
capped handle. -/
theorem body_raw (hw : 0<w) (small : w≤1/8) {θ : E} (hθ : ‖θ‖=1) (q : ℝ × ℝ) (hq : 0≤q.2)
    (out : ∀ i, ((θ,q) : T)∉core₀ w i) :
    ((q.1,q.2 • θ)∈A.body ↔ (q.1,q.2 • θ)∈handleBody m) := by
  by_cases far : |q.1|≤3-w ∨ 3+w≤|q.1|
  · exact A.raw _ _ far
  have lower : 3-w < |q.1| := not_le.mp fun h => far (Or.inl h)
  have upper : |q.1|<3+w := not_le.mp fun h => far (Or.inr h)
  have norm : ‖q.2 • θ‖=q.2 := by rw [norm_smul,hθ,mul_one,Real.norm_of_nonneg hq]
  obtain ⟨lo,hi⟩ := A.ref_bounds small (abs_le.mpr ⟨by linarith,by linarith⟩ : abs (|q.1|-3)≤w)
  have radial : q.2<1/2 ∨ 2<q.2 := by
    by_contra mid
    have l : (1/2:ℝ)≤q.2 := not_lt.mp fun h => mid (Or.inl h)
    have u : q.2≤2 := not_lt.mp fun h => mid (Or.inr h)
    rcases le_or_gt 0 q.1 with nonneg|neg
    · rw [abs_of_nonneg nonneg] at lower upper
      refine out true ⟨mem_sphere_zero_iff_norm.mpr hθ,⟨?_,?_⟩,⟨l,u⟩⟩
      · change 3*rimSign true-w≤q.1
        rw [rimSign_true]
        linarith
      · change q.1≤3*rimSign true+w
        rw [rimSign_true]
        linarith
    · rw [abs_of_neg neg] at lower upper
      refine out false ⟨mem_sphere_zero_iff_norm.mpr hθ,⟨?_,?_⟩,⟨l,u⟩⟩
      · change 3*rimSign false-w≤q.1
        rw [rimSign_false]
        linarith
      · change q.1≤3*rimSign false+w
        rw [rimSign_false]
        linarith
  rw [A.profile,handleBody_slice,norm]
  change 1/4≤A.g q.1*(16-q.1^2) at lo
  change A.g q.1*(16-q.1^2)≤4 at hi
  have gap : (|q.1|-3)^2≤1/64 := by
    have l : -(1/8:ℝ)≤|q.1|-3 := by linarith
    have u : |q.1|-3≤1/8 := by linarith
    nlinarith
  rcases radial with inner|outer
  · refine iff_of_true (by nlinarith) ?_
    split_ifs with h
    · obtain ⟨l,u⟩ := abs_le.mp h
      nlinarith
    · nlinarith
  · refine iff_of_false (by nlinarith) ?_
    split_ifs with h
    · intro k
      nlinarith [sq_nonneg (q.1/3)]
    · intro k
      nlinarith [sq_nonneg (|q.1|-3)]

end Reference
end TwoRims
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
