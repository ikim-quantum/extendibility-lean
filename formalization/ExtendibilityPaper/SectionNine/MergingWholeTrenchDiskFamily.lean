import ExtendibilityPaper.SectionNine.MergingWholeTrenchCollar

/-!
# Sliding the trench centers out of the parallel ball

The top function `height - b/2` is held fixed. The center of each trench is
moved from height `b/2` to height `h ≥ b/2`: the squared-distance function
becomes `Q_h = dist² - 2·h·height + h²`, which is the trench function at
scale `2h`, and the wall becomes `(b²/16 - Q_h)/b`.

* At `h = b/2` the slid rounded function is the original rounded function and
  the slid body is the original rounded tube body.
* At `h = b` the slid body is the whole parallel ball.
* At distance at least `5b/8` from the rim the slid function is the top
  function, for every `h ≥ b/2`.
* On the zero level of a slid function near its rim the gradient has norm at
  least `1/6`, for every `h ≥ b/2` with `2h ≤ s/4`. The outward component of
  the wall gradient is `2(h - height)/b` up to the chord error, which is
  nonnegative below the top; where it is small the tangential component of the
  wall gradient is large, so it cannot cancel the top gradient.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

section Algebra

/-- Chord bounds on the level: the height is nonnegative and the outward
component of the chord is small. -/
private theorem slide_chord_bounds {b n h W k : ℝ} (hb : 0 < b)
    (chord : 6*b*|k| ≤ W) (hbh : b/2 ≤ h) (nhigh : n ≤ b/2)
    (dnonneg : 0 ≤ W + 2*n*k + n^2)
    (level2 : W + 2*n*k + (n-h)^2 ≤ b^2/16 + b^2/32) :
    |k| ≤ 3*b/160 ∧ k^2 ≤ W/320 ∧ 6*(2*n*k) ≤ W := by
  set K := |k| with hK
  have K0 : 0 ≤ K := abs_nonneg k
  have kle : k ≤ K := le_abs_self k
  have kge : -K ≤ k := neg_abs_le k
  have hn0 : 0 ≤ n := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos (show 0 < h by linarith) (neg_pos.mpr hneg),
      mul_self_le_mul_self (show 0 ≤ b/2 by linarith) hbh]
  have p1 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K - k by linarith)
  have p2 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K + k by linarith)
  have p3 := mul_nonneg (show 0 ≤ b - 2*n by linarith) K0
  have pair1 : 6*(2*n*k) ≤ W := by linarith
  have pair2 : -W ≤ 6*(2*n*k) := by linarith
  have Whigh : W ≤ 9*b^2/80 := by linarith [sq_nonneg (n-h)]
  have Kb : K ≤ 3*b/160 := by
    by_contra bad
    push Not at bad
    nlinarith [mul_pos hb (sub_pos.mpr bad)]
  refine ⟨Kb,?_,pair1⟩
  have hsq : k^2 = K^2 := by rw [hK,sq_abs]
  rw [hsq]
  nlinarith [mul_nonneg K0 (sub_nonneg.mpr Kb)]

/-- Either the outward coefficient or the tangential part is large. `m` is
the depth of the point below the trench center and `X` the squared
tangential chord. -/
private theorem slide_square_bound {b θ m k X : ℝ} (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm : 0 ≤ m) (hk : |k| ≤ 3*b/160) (hX0 : 0 ≤ X)
    (alt : b/8 ≤ m ∨ b^2/26 ≤ X) :
    b^2/36 ≤ (θ*b + 2*(1-θ)*(m - k))^2 + 4*(1-θ)^2*X := by
  have hβ0 : 0 ≤ 1-θ := by linarith
  obtain ⟨klow,khigh⟩ := abs_le.mp hk
  have tang0 : 0 ≤ 4*(1-θ)^2*X := mul_nonneg (by positivity) hX0
  set A := θ*b + 2*(1-θ)*(m - k) with hAdef
  rcases alt with deep | tang
  · have g1 : 17*b/160*(1-θ) ≤ (1-θ)*(m - k) := by
      have := mul_nonneg hβ0 (show 0 ≤ m - k - 17*b/160 by linarith)
      linarith
    have g2 : 0 ≤ θ*b := mul_nonneg hθ0 hb.le
    have hA : 17*b/80 ≤ A := by rw [hAdef]; linarith
    have hsq := mul_self_le_mul_self (show 0 ≤ 17*b/80 by positivity) hA
    nlinarith [sq_nonneg b]
  · rcases le_total (1/2) θ with mostlyTop | mostlyWall
    · have g1 : 0 ≤ (1-θ)*m := mul_nonneg hβ0 hm
      have g2 : (1-θ)*k ≤ (1-θ)*(3*b/160) := mul_le_mul_of_nonneg_left khigh hβ0
      have g3 : 2*(1-θ)*(3*b/160) ≤ 3*b/160 := by
        have := mul_nonneg (show 0 ≤ 1 - 2*(1-θ) by linarith) (show 0 ≤ 3*b/160 by positivity)
        linarith
      have g4 : b/2 ≤ θ*b := by
        have := mul_le_mul_of_nonneg_right mostlyTop hb.le
        linarith
      have hA : b/6 ≤ A := by rw [hAdef]; linarith
      have hsq := mul_self_le_mul_self (show 0 ≤ b/6 by positivity) hA
      nlinarith [sq_nonneg b]
    · have hβ2 : 1 ≤ 4*(1-θ)^2 := by nlinarith
      have g1 : X ≤ 4*(1-θ)^2*X := by
        have := mul_nonneg (show 0 ≤ 4*(1-θ)^2 - 1 by linarith) hX0
        linarith
      nlinarith [sq_nonneg A,sq_nonneg b]

/-- The scalar inequality behind the gradient bound. `W` is the squared chord
and `k` its outward component. -/
private theorem slide_gradient_algebra {b n h θ W k : ℝ} (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (chord : 6*b*|k| ≤ W) (hbh : b/2 ≤ h) (nhigh : n ≤ b/2)
    (dnonneg : 0 ≤ W + 2*n*k + n^2)
    (level1 : b^2/16 ≤ W + 2*n*k + (n-h)^2)
    (level2 : W + 2*n*k + (n-h)^2 ≤ b^2/16 + b^2/32) :
    b^2/36 ≤ 4*(1-θ)^2*W - 4*(1-θ)*(θ*b - 2*(1-θ)*(n-h))*k + (θ*b - 2*(1-θ)*(n-h))^2 := by
  obtain ⟨Kb,hk2,pair1⟩ := slide_chord_bounds hb chord hbh nhigh dnonneg level2
  have hm : 0 ≤ h - n := by linarith
  have hW0 : 0 ≤ W := le_trans (by positivity) chord
  have hX0 : 0 ≤ W - k^2 := by linarith
  have ident : 4*(1-θ)^2*W - 4*(1-θ)*(θ*b - 2*(1-θ)*(n-h))*k + (θ*b - 2*(1-θ)*(n-h))^2 =
      (θ*b + 2*(1-θ)*((h-n) - k))^2 + 4*(1-θ)^2*(W - k^2) := by ring
  rw [ident]
  apply slide_square_bound hb hθ0 hθ1 hm Kb hX0
  rcases le_total (b/8) (h-n) with deep | shallow
  · exact Or.inl deep
  · right
    have msq : (h-n)^2 ≤ b^2/64 := by nlinarith [mul_nonneg hm (sub_nonneg.mpr shallow)]
    have hnh : (n-h)^2 = (h-n)^2 := by ring
    have Wlow : 9*b^2/224 ≤ W := by rw [hnh] at level1; linarith
    nlinarith [sq_nonneg b]

variable {d : ℕ}

private theorem shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖ = 1) :
    ‖w + t • N‖^2 = ‖w‖^2 + 2*t*⟪w,N⟫_ℝ + t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
  ring

/-- The convex combination of the top gradient and the slid wall gradient has
norm at least `1/6` on the level, for every center height `h ≥ b/2`. -/
private theorem slide_gradient_norm {b n h θ : ℝ} {w N : Ambient d} (hb : 0 < b)
    (unit : ‖N‖ = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (chord : 6*b*|⟪w,N⟫_ℝ| ≤ ‖w‖^2) (hbh : b/2 ≤ h) (nhigh : n ≤ b/2)
    (dnonneg : 0 ≤ ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2)
    (level1 : b^2/16 ≤ ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-h)^2)
    (level2 : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-h)^2 ≤ b^2/16 + b^2/32) :
    1/6 ≤ ‖θ • innerSL ℝ N + (1-θ) • b⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-h) • N))‖ := by
  have core := slide_gradient_algebra hb hθ0 hθ1 chord hbh nhigh dnonneg level1 level2
  have form : θ • innerSL ℝ N + (1-θ) • b⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-h) • N)) =
      innerSL ℝ (b⁻¹ • ((-(2*(1-θ))) • w + (θ*b - 2*(1-θ)*(n-h)) • N)) := by
    ext z
    simp only [add_apply,smul_apply,neg_apply,innerSL_apply_apply,
      real_inner_smul_left,inner_add_left,smul_eq_mul]
    field_simp
    ring
  rw [form,innerSL_apply_norm,norm_smul,norm_inv,Real.norm_of_nonneg hb.le,inv_mul_eq_div,
    le_div_iff₀ hb]
  have expand : ‖(-(2*(1-θ))) • w + (θ*b - 2*(1-θ)*(n-h)) • N‖^2 =
      4*(1-θ)^2*‖w‖^2 - 4*(1-θ)*(θ*b - 2*(1-θ)*(n-h))*⟪w,N⟫_ℝ +
        (θ*b - 2*(1-θ)*(n-h))^2 := by
    rw [shift_sq _ _ _ unit,norm_smul,real_inner_smul_left,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have : (1/6*b)^2 ≤ ‖(-(2*(1-θ))) • w + (θ*b - 2*(1-θ)*(n-h)) • N‖^2 := by
    rw [expand]; linarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp this

end Algebra

section Generic
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The wall function of a trench whose center has been moved to height `h`. -/
def slideWall (rim : Set (Ambient d)) (b h : ℝ) (x : Ambient d) : ℝ :=
  (b^2/16 - trenchFunction F ν tube rim (2*h) x)/b

/-- The rounded function of the slid trench; the top function is unchanged. -/
def slideTrench (rim : Set (Ambient d)) (b c h : ℝ) (x : Ambient d) : ℝ :=
  smoothMax (c*b) (seamTop F ν tube b x) (slideWall F ν tube rim b h x)

/-- At center height `b/2` the slid function is the original rounded function. -/
theorem slideTrench_half (rim : Set (Ambient d)) (b c : ℝ) :
    slideTrench F ν tube rim b c (b/2) = roundedTrench F ν tube rim b c := by
  funext x
  rw [slideTrench,slideWall,roundedTrench,seamWall,show 2*(b/2) = b by ring]

theorem seamTop_le_slideTrench {rim : Set (Ambient d)} {b c : ℝ} (hb : 0 < b) (hc0 : 0 < c)
    (h : ℝ) (x : Ambient d) : seamTop F ν tube b x ≤ slideTrench F ν tube rim b c h x :=
  le_smoothMax_left (mul_pos hc0 hb) _ _

/-- The totalized signed height is bounded by the distance to any nonempty
subset of the sphere. -/
theorem abs_signedNormalHeight_le_infDist {rim : Set (Ambient d)} (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) (x : Ambient d) :
    |F.signedNormalHeight ν tube x| ≤ infDist x rim := by
  by_cases hx : x ∈ thickening s (range F.boundaryMap)
  · rw [F.abs_signedNormalHeight ν tube hx]
    exact infDist_le_infDist_of_subset hsub hne
  · have hzero : F.signedNormalHeight ν tube x = 0 := by
      simp [SmoothDiskEmbedding.signedNormalHeight,hx]
    rw [hzero,abs_zero]
    exact infDist_nonneg

/-- At distance at least `5b/8` from the rim the slid function is exactly the
top function, for every center height `h ≥ b/2`. -/
theorem slideTrench_eq_seamTop_of_far {rim : Set (Ambient d)} (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) {b c h : ℝ} (hb : 0 < b) (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hbh : b/2 ≤ h) {x : Ambient d} (far : 5*b/8 ≤ infDist x rim) :
    slideTrench F ν tube rim b c h x = seamTop F ν tube b x := by
  apply smoothMax_of_le (mul_pos hc0 hb)
  have hD := abs_le.mp (abs_signedNormalHeight_le_infDist F ν tube hne hsub x)
  set n := F.signedNormalHeight ν tube x with hn
  set D := infDist x rim with hDdef
  have D0 : 0 ≤ D := infDist_nonneg
  have sq := mul_self_le_mul_self (show 0 ≤ 5*b/8 by positivity) far
  have cb : c*b^2 ≤ b^2/32 := by nlinarith [sq_nonneg b]
  have key : b^2/16 + c*b^2 + b^2/2 - h^2 + (2*h-b)*n ≤ D^2 := by
    rcases le_total n (5*b/8) with low | high
    · nlinarith [sq_nonneg (h - 5*b/8),
        mul_le_mul_of_nonneg_left low (show 0 ≤ 2*h-b by linarith)]
    · have hn2 : n^2 ≤ D^2 := by nlinarith [hD.2]
      nlinarith [sq_nonneg (n-h),mul_le_mul_of_nonneg_left high hb.le]
  rw [slideWall,seamTop,trenchFunction,div_add' _ _ _ hb.ne',div_le_iff₀ hb]
  nlinarith

/-- On the zero level of a slid rounded function within reach of its rim the
gradient has norm at least `1/6`, uniformly in the center height. -/
theorem slideTrench_gradient {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {b c h : ℝ} (hb : 0 < b) (hbh : b/2 ≤ h)
    (hhs : 2*h ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/32) {x : Ambient d}
    (hzero : slideTrench F ν tube rim b c h x = 0) (hx : infDist x rim < s) :
    1/6 ≤ ‖fderiv ℝ (slideTrench F ν tube rim b c h) x‖ := by
  have hh : 0 < 2*h := by linarith
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hx
  obtain ⟨w,chord,dsq,dQ⟩ :=
    tube_point_data F ν tube hcompact hrim hsub reach curv hh hhs p n hn hx
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  have du : HasFDerivAt (seamTop F ν tube b) (innerSL ℝ (ν.map p))
      (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) :=
    (F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn).sub_const (b/2)
  rw [show 2*h/2 = h by ring] at dQ
  have dv : HasFDerivAt (slideWall F ν tube rim b h)
      (b⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-h) • ν.map p)))
      (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) := by
    have h' := (dQ.const_sub (b^2/16)).const_mul b⁻¹
    have e : slideWall F ν tube rim b h =
        fun y => b⁻¹ * (b^2/16 - trenchFunction F ν tube rim (2*h) y) := by
      funext y; rw [slideWall,div_eq_inv_mul]
    rw [e]; exact h'
  have hε : 0 < c*b := mul_pos hc0 hb
  have df : HasFDerivAt (slideTrench F ν tube rim b c h) _ _ :=
    hasFDerivAt_smoothMax_comp hε.ne' du dv
  set x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n) with hxdef
  set N := ν.map p with hN
  set u := seamTop F ν tube b x with hu
  set v := slideWall F ν tube rim b h x with hv
  have unit : ‖N‖ = 1 := ν.norm_one p
  have hu' : u = n - b/2 := by rw [hu,seamTop,height]
  have hv' : v*b = b^2/16 - (‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - 2*h*n + (2*h)^2/4) := by
    rw [hv,slideWall,trenchFunction,height,dsq,div_mul_cancel₀ _ hb.ne']
  change smoothMax (c*b) u v = 0 at hzero
  rw [df.fderiv]
  rcases le_or_gt (v + c*b) u with top | notTop
  · rw [smoothMaxWeight_of_le hε top,one_smul,sub_self,zero_smul,add_zero,innerSL_apply_norm,unit]
    norm_num
  · have hu0 : u ≤ 0 := hzero ▸ le_smoothMax_left hε u v
    have hv0 : v ≤ 0 := hzero ▸ le_smoothMax_right hε u v
    have hvl : -(c*b) ≤ v := by
      have := smoothMax_le_add hε notTop.le
      linarith
    have hcb : c*b ≤ b/32 := by nlinarith
    have va0 : v*b ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hv0) hb.le]
    have val : -(b^2/32) ≤ v*b := by
      nlinarith [mul_le_mul_of_nonneg_right hvl hb.le,mul_le_mul_of_nonneg_right hcb hb.le]
    have e : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-h)^2 =
        ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - 2*h*n + (2*h)^2/4 := by ring
    have chord' : 6*b*|⟪w,N⟫_ℝ| ≤ ‖w‖^2 := by
      refine le_trans ?_ chord
      nlinarith [abs_nonneg ⟪w,N⟫_ℝ]
    have dnonneg : 0 ≤ ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 := by rw [← dsq]; positivity
    exact slide_gradient_norm hb unit (smoothMaxWeight_nonneg _ _ _) (smoothMaxWeight_le_one _ _ _)
      chord' hbh (by linarith) dnonneg (by rw [e]; linarith) (by rw [e]; linarith)

end Generic

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The parallel ball cut by the two slid rounded trenches. -/
def slideBody (b c h : ℝ) : Set (Ambient d) :=
  {x | x ∈ cthickening (b/2) F.image ∧ ∀ j, slideTrench F outN outTube
    (F.boundaryMap '' rim i j) b c h x ≤ 0}

/-- At center height `b/2` the slid body is the original rounded tube body. -/
theorem slideBody_half (b c : ℝ) :
    slideBody F i ν hs tube b c (b/2) = roundedTubeBody F i ν hs tube b c := by
  ext x
  simp only [slideBody,roundedTubeBody,mem_ofPred_eq,slideTrench_half]

/-- At center height `b` both trenches have left the parallel ball: the slid
body is the whole parallel ball. -/
theorem slideBody_full (hd : 2 ≤ d) {b c : ℝ} (hb : 0 < b) (hc0 : 0 < c) (hc1 : c ≤ 1/32) :
    slideBody F i ν hs tube b c b = cthickening (b/2) F.image := by
  ext x
  refine ⟨fun hx => hx.1,fun hx => ⟨hx,fun j => ?_⟩⟩
  have hε : 0 < c*b := mul_pos hc0 hb
  have height := signedHeight_le_on_parallel_ball F ν hs tube (show 0 ≤ b/2 by positivity) hx
  have hD := abs_le.mp (abs_signedNormalHeight_le_infDist F outN outTube
    (physical_rim_nonempty F i hd j) (image_subset_range _ _) x)
  set n := F.signedNormalHeight outN outTube x with hn
  set D := infDist x (F.boundaryMap '' rim i j) with hDdef
  have hu : seamTop F outN outTube b x ≤ 0 := by rw [seamTop]; linarith
  have hwall : slideWall F outN outTube (F.boundaryMap '' rim i j) b b x + c*b ≤ 0 := by
    rw [slideWall,trenchFunction,div_add' _ _ _ hb.ne',div_nonpos_iff]
    refine Or.inr ⟨?_,hb.le⟩
    have hn2 : n^2 ≤ D^2 := by nlinarith [hD.1,hD.2]
    nlinarith [mul_nonneg (show 0 ≤ b/2 - n by linarith) hb.le,
      mul_nonneg (show 0 ≤ b/2 - n by linarith) (show 0 ≤ b/2 - n by linarith),
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg b)]
  rw [slideTrench]
  rcases le_total (slideWall F outN outTube (F.boundaryMap '' rim i j) b b x + c*b)
    (seamTop F outN outTube b x) with top | wall
  · rw [smoothMax_of_le hε top]
    exact hu
  · exact (smoothMax_le_add hε wall).trans hwall

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideTrench_half,
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideTrench_eq_seamTop_of_far,
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideTrench_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideBody_half,
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideBody_full] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
