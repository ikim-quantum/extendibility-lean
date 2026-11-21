import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothRealization
import ExtendibilityPaper.SectionNine.MergingSmoothMin
import ExtendibilityPaper.Geometry.SmoothHoledBall

/-! The fixed bridge shape as a smooth immersed region.

The round ball with two round holes is a regular sublevel, hence a compact
smooth manifold with boundary whose inclusion is an injective immersed
region with range the round source. The realization by the fixed bridge
shape is a second immersed region on the same manifold with the same
boundary. Its map is the physical realization, so it is one normalized
smooth bridge chosen before any scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open scoped Topology ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle StandardMerging
variable {n : ℕ} [NeZero n]
local notation "E" => Geometry.Ambient n

/-- One scalar function whose strict sublevel is the union of the two
round holes. Near each hole it is the squared distance of that hole. -/
def holeFunction (u v : E) (r : ℝ) (z : E) : ℝ := smoothMin (1/8) (‖z-u‖^2-r^2) (‖z-v‖^2-r^2)

section Holes
variable {u v : Geometry.Ambient n} {r : ℝ}

omit [NeZero n] in
private theorem far_of_near (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) {z : E}
    (h : ‖z-u‖^2-r^2≤1/4) : ‖z-u‖^2-r^2+1/8≤‖z-v‖^2-r^2 ∧ 1≤‖z-v‖^2-r^2 := by
  have h1 : ‖z-u‖≤3/4 := by
    by_contra! hc
    nlinarith [norm_nonneg (z-u)]
  have tri := dist_triangle u z v
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev u z] at tri
  rw [dist_eq_norm] at sep
  have h2 : 5/4≤‖z-v‖ := by linarith
  constructor <;> nlinarith [norm_nonneg (z-v)]

omit [NeZero n] in
theorem holeFunction_left (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) {z : E}
    (h : ‖z-u‖^2-r^2≤1/4) : holeFunction u v r z=‖z-u‖^2-r^2 :=
  smoothMin_of_le (by norm_num) (far_of_near sep small hr h).1

omit [NeZero n] in
theorem holeFunction_right (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) {z : E}
    (h : ‖z-v‖^2-r^2≤1/4) : holeFunction u v r z=‖z-v‖^2-r^2 :=
  smoothMin_of_ge (by norm_num) (far_of_near (u:=v) (v:=u) (by rwa [dist_comm]) small hr h).1

omit [NeZero n] in
theorem holeFunction_pos {z : E} (ha : 1/4<‖z-u‖^2-r^2) (hb : 1/4<‖z-v‖^2-r^2) :
    0<holeFunction u v r z := by
  unfold holeFunction
  by_cases h1 : ‖z-u‖^2-r^2+1/8≤‖z-v‖^2-r^2
  · rw [smoothMin_of_le (by norm_num) h1]; linarith
  by_cases h2 : ‖z-v‖^2-r^2+1/8≤‖z-u‖^2-r^2
  · rw [smoothMin_of_ge (by norm_num) h2]; linarith
  have h := smoothMax_le_add (ε:=1/8) (u:=-(‖z-u‖^2-r^2)) (v:=-(‖z-v‖^2-r^2)) (by norm_num) (by linarith)
  unfold smoothMin
  linarith

omit [NeZero n] in
private theorem sq_cases (c : E) (z : E) (hr : 0<r) :
    (‖z-c‖^2-r^2≤0 ↔ z∈closedBall c r) ∧ (‖z-c‖^2-r^2<0 ↔ z∈ball c r) ∧
      (‖z-c‖^2-r^2=0 ↔ z∈sphere c r) := by
  rw [mem_closedBall,mem_ball,mem_sphere,dist_eq_norm]
  have h0 := norm_nonneg (z-c)
  refine ⟨⟨fun h => by nlinarith,fun h => by nlinarith⟩,⟨fun h => by nlinarith,fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith,fun h => by rw [h]; ring⟩⟩

omit [NeZero n] in
/-- Sign of the hole function. -/
theorem holeFunction_sign (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) (z : E) :
    (holeFunction u v r z≤0 ↔ z∈closedBall u r ∪ closedBall v r) ∧
      (holeFunction u v r z<0 ↔ z∈ball u r ∪ ball v r) ∧
      (holeFunction u v r z=0 ↔ z∈sphere u r ∪ sphere v r) := by
  obtain ⟨u1,u2,u3⟩ := sq_cases u z hr
  obtain ⟨v1,v2,v3⟩ := sq_cases v z hr
  by_cases ha : ‖z-u‖^2-r^2≤1/4
  · have e := holeFunction_left sep small hr ha
    have hb : 0<‖z-v‖^2-r^2 := by linarith [(far_of_near sep small hr ha).2]
    rw [e]
    refine ⟨⟨fun h => Or.inl (u1.mp h),?_⟩,⟨fun h => Or.inl (u2.mp h),?_⟩,⟨fun h => Or.inl (u3.mp h),?_⟩⟩
    · rintro (h|h)
      · exact u1.mpr h
      · linarith [v1.mpr h]
    · rintro (h|h)
      · exact u2.mpr h
      · linarith [v2.mpr h]
    · rintro (h|h)
      · exact u3.mpr h
      · linarith [v3.mpr h]
  by_cases hb : ‖z-v‖^2-r^2≤1/4
  · have e := holeFunction_right sep small hr hb
    have ha' : 0<‖z-u‖^2-r^2 := by linarith
    rw [e]
    refine ⟨⟨fun h => Or.inr (v1.mp h),?_⟩,⟨fun h => Or.inr (v2.mp h),?_⟩,⟨fun h => Or.inr (v3.mp h),?_⟩⟩
    · rintro (h|h)
      · linarith [u1.mpr h]
      · exact v1.mpr h
    · rintro (h|h)
      · linarith [u2.mpr h]
      · exact v2.mpr h
    · rintro (h|h)
      · linarith [u3.mpr h]
      · exact v3.mpr h
  have pos := holeFunction_pos (lt_of_not_ge ha) (lt_of_not_ge hb)
  refine ⟨⟨fun h => by linarith,?_⟩,⟨fun h => by linarith,?_⟩,⟨fun h => by linarith,?_⟩⟩
  · rintro (h|h)
    · linarith [u1.mpr h]
    · linarith [v1.mpr h]
  · rintro (h|h)
    · linarith [u2.mpr h]
    · linarith [v2.mpr h]
  · rintro (h|h)
    · linarith [u3.mpr h]
    · linarith [v3.mpr h]

omit [NeZero n] in
theorem holeFunction_smooth (u v : E) (r : ℝ) : ContDiff ℝ ∞ (holeFunction u v r) := by
  have ha (c : E) : ContDiff ℝ ∞ (fun z : E => ‖z-c‖^2-r^2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  exact (contDiff_smoothMin (1/8)).comp ((ha u).prodMk (ha v))

omit [NeZero n] in
/-- The differential of one squared distance. -/
theorem fderiv_sq_apply (c z w : E) :
    fderiv ℝ (fun y : E => ‖y-c‖^2-r^2) z w=2*⟪z-c,w⟫_ℝ := by
  have hd : HasFDerivAt (fun y : E => ‖y-c‖^2-r^2)
      ((2 • innerSL ℝ (z-c)).comp (ContinuousLinearMap.id ℝ E)) z :=
    (((hasStrictFDerivAt_norm_sq (z-c)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c))).sub_const _
  rw [hd.fderiv]
  simp [two_smul,two_mul,inner_sub_left]

omit [NeZero n] in
private theorem sq_regular (c : E) {z : E} (hz : z∈sphere c r) (hr : 0<r) :
    0<‖fderiv ℝ (fun y : E => ‖y-c‖^2-r^2) z‖ := by
  apply norm_pos_iff.mpr
  intro zero
  have h := fderiv_sq_apply (r:=r) c z (z-c)
  rw [zero,real_inner_self_eq_norm_sq] at h
  rw [mem_sphere,dist_eq_norm] at hz
  rw [hz] at h
  have h0 : (0:ℝ)=2*r^2 := by simpa using h
  nlinarith

omit [NeZero n] in
/-- The hole function is regular on both hole spheres. -/
theorem holeFunction_regular (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r)
    (z : {z : E | holeFunction u v r z=0}) : 0<‖fderiv ℝ (holeFunction u v r) z.val‖ := by
  rcases ((holeFunction_sign sep small hr z.val).2.2).mp z.property with h|h
  · have near : ∀ᶠ y in 𝓝 z.val, ‖y-u‖^2-r^2≤1/4 := by
      have c : Continuous (fun y : E => ‖y-u‖^2-r^2) := by fun_prop
      have lt : ‖z.val-u‖^2-r^2<1/4 := by
        rw [mem_sphere,dist_eq_norm] at h; rw [h]; norm_num
      exact (c.continuousAt.eventually_lt_const lt).mono fun _ hy => hy.le
    have germ : holeFunction u v r =ᶠ[𝓝 z.val] (fun y : E => ‖y-u‖^2-r^2) :=
      near.mono fun y hy => holeFunction_left sep small hr hy
    rw [germ.fderiv_eq]
    exact sq_regular u h hr
  · have near : ∀ᶠ y in 𝓝 z.val, ‖y-v‖^2-r^2≤1/4 := by
      have c : Continuous (fun y : E => ‖y-v‖^2-r^2) := by fun_prop
      have lt : ‖z.val-v‖^2-r^2<1/4 := by
        rw [mem_sphere,dist_eq_norm] at h; rw [h]; norm_num
      exact (c.continuousAt.eventually_lt_const lt).mono fun _ hy => hy.le
    have germ : holeFunction u v r =ᶠ[𝓝 z.val] (fun y : E => ‖y-v‖^2-r^2) :=
      near.mono fun y hy => holeFunction_right sep small hr hy
    rw [germ.fderiv_eq]
    exact sq_regular v h hr

omit [NeZero n] in
theorem holeFunction_hole (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) :
    {z : E | holeFunction u v r z≤(0:ℝ)} ⊆ ball (0:E) 3 := by
  intro z hz
  rw [mem_ball,dist_zero_right]
  rcases ((holeFunction_sign sep small hr z).1).mp hz with h|h
  · have := mem_closedBall.mp h
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le z u]
  · have := mem_closedBall.mp h
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le z v]

omit [NeZero n] in
/-- The sublevel of the product defining function is the round source. -/
theorem roundBridge_eq (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) :
    {z : E | SmoothHoledBall.definingFunction (holeFunction u v r) 0 (0:E) 3 z≤0}=roundSource u v r := by
  rw [SmoothHoledBall.sublevel_eq (by norm_num : (0:ℝ)<3) (holeFunction_hole hu hv sep small hr)]
  unfold roundSource
  congr 1
  ext z
  exact (holeFunction_sign sep small hr z).2.1

end Holes

section Region
variable {u v : Geometry.Ambient n} {r : ℝ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r)

local notation "g" => holeFunction u v r
local notation "hg" => holeFunction_smooth u v r
local notation "hL" => (by norm_num : (0:ℝ)<3)
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "M" => SmoothHoledBall.Source g 0 (0:E) 3
local notation "N" => SmoothHoledBall.Boundary g 0 (0:E) 3

/-- The round chart of the two-holed ball: the literal inclusion. -/
theorem roundChart_spec :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    Function.Injective (SmoothHoledBall.immersedRegion hg hL hhole hreg).map ∧
      range (SmoothHoledBall.immersedRegion hg hL hhole hreg).map=roundSource u v r := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  refine ⟨fun a b h => Subtype.ext h,?_⟩
  rw [←roundBridge_eq hu hv sep small hr]
  exact Subtype.range_coe

/-- A map on the round source which agrees near each point with a smooth
regular map is an immersed region on the smooth two-holed ball, with the
boundary of the round chart. -/
theorem exists_immersedRegion_of_local (ψ : E → E)
    (hψ : ∀ z∈roundSource u v r, ∃ O : Set E, IsOpen O ∧ z∈O ∧ ∃ Ψ : E → E, ContDiffOn ℝ ∞ Ψ O ∧
      (∀ z'∈O, Function.Injective (fderiv ℝ Ψ z')) ∧ ∀ z'∈O ∩ roundSource u v r, ψ z'=Ψ z') :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ p : ImmersedRegion n M N,
      p.boundary=(SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary ∧ ∀ m : M, p.map m=ψ m.val := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have hf := SmoothHoledBall.contDiff_definingFunction hg 0 (0:E) 3
  have hr' := SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg
  have mem (m : M) : m.val∈roundSource u v r := by
    rw [←roundBridge_eq hu hv sep small hr]; exact m.property
  have hval : ContMDiff (𝓡∂ n) (𝓡 n) ∞ (fun x : M => x.val) := SmoothSublevel.contMDiff_sublevel_coe hf hr'
  have germ (m : M) {O : Set E} (oO : IsOpen O) (hO : m.val∈O) {Ψ : E → E}
      (eqΨ : ∀ z'∈O ∩ roundSource u v r, ψ z'=Ψ z') :
      (fun x : M => ψ x.val) =ᶠ[𝓝 m] (fun x : M => Ψ x.val) := by
    filter_upwards [(oO.preimage continuous_subtype_val).mem_nhds hO] with x hx
    exact eqΨ x.val ⟨hx,mem x⟩
  have smooth : ContMDiff (𝓡∂ n) (𝓡 n) ∞ (fun x : M => ψ x.val) := by
    intro m
    obtain ⟨O,oO,hO,Ψ,sΨ,_,eqΨ⟩ := hψ m.val (mem m)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (germ m oO hO eqΨ)
    exact ((sΨ.contDiffAt (oO.mem_nhds hO)).contMDiffAt).comp m hval.contMDiffAt
  refine ⟨⟨(SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary,⟨fun x : M => ψ x.val,smooth⟩,?_⟩,rfl,
    fun _ => rfl⟩
  intro m
  obtain ⟨O,oO,hO,Ψ,sΨ,rΨ,eqΨ⟩ := hψ m.val (mem m)
  change Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) (fun x : M => ψ x.val) m)
  rw [(germ m oO hO eqΨ).mfderiv_eq]
  have dΨ : DifferentiableAt ℝ Ψ m.val := (sΨ.contDiffAt (oO.mem_nhds hO)).differentiableAt (by simp)
  have dval : MDifferentiableAt (𝓡∂ n) (𝓡 n) (fun x : M => x.val) m := hval.mdifferentiableAt (by simp)
  change Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) (Ψ ∘ fun x : M => x.val) m)
  rw [mfderiv_comp m dΨ.mdifferentiableAt dval,mfderiv_eq_fderiv]
  exact (rΨ _ hO).comp (SmoothSublevel.mfderiv_sublevel_coe_injective hf hr' m)

end Region
end ExtendibilityPaper.SectionNine.HairpinJoin
