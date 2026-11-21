import ExtendibilityPaper.SectionNine.MergingTrenchCollar
import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-!
# The rounded seam of the merging trench

The trench flank is the level `Q = a²/16` of the trench function and the top
face is the height `a/2`. In the scaled coordinates `u = height - a/2` and
`v = (a²/16 - Q)/a` the material near their intersection is `max u v ≤ 0`.
The rounded surface is the zero level of the smooth maximum of `u` and `v` at
transition width `c·a`, cut off at distance `3a/4` from the rim. This patch
consists of the whole flank below the strip, the rounded seam, and a collar of
the top face. Its normal offset is injective through depth `c·a/400` for
every `0 < c ≤ 1/32`.

The gradient bound in the strip is derived from the geometry of the wall, not
assumed: the chord estimate of the embedded tube controls the pairing of the
two branch gradients.
-/
noncomputable section
open Set Metric
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The scaled defining function of the top face; negative below it. -/
def seamTop (a : ℝ) (x : Ambient d) : ℝ := F.signedNormalHeight ν tube x - a/2

/-- The scaled defining function of the flank; positive inside the trench. -/
def seamWall (rim : Set (Ambient d)) (a : ℝ) (x : Ambient d) : ℝ :=
  (a^2/16 - trenchFunction F ν tube rim a x)/a

/-- The rounded defining function at transition width `c·a`. -/
def roundedTrench (rim : Set (Ambient d)) (a c : ℝ) (x : Ambient d) : ℝ :=
  smoothMax (c*a) (seamTop F ν tube a x) (seamWall F ν tube rim a x)

/-- The rounded flank, seam, and top collar. -/
def roundedTrenchPatch (rim : Set (Ambient d)) (a c : ℝ) : Set (Ambient d) :=
  {x | roundedTrench F ν tube rim a c x = 0 ∧ infDist x rim < 3*a/4}

/-! ### Agreement with the two branches outside the strip -/

theorem roundedTrench_eq_seamTop {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    {x : Ambient d} (h : seamWall F ν tube rim a x + c*a ≤ seamTop F ν tube a x) :
    roundedTrench F ν tube rim a c x = seamTop F ν tube a x :=
  smoothMax_of_le (mul_pos hc0 ha) h

theorem roundedTrench_eq_seamWall {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a) (hc0 : 0 < c)
    {x : Ambient d} (h : seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x) :
    roundedTrench F ν tube rim a c x = seamWall F ν tube rim a x :=
  smoothMax_of_ge (mul_pos hc0 ha) h

omit [NeZero d] in
private theorem normal_shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖ = 1) :
    ‖w + t • N‖^2 = ‖w‖^2 + 2*t*⟪w,N⟫_ℝ + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hN, Real.norm_eq_abs, mul_one, sq_abs]
  ring

include tube in
private theorem boundary_chord (p : Boundary d) {y : Ambient d} (hy : y ∈ range F.boundaryMap)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4) :
    6*a*|⟪F.boundaryMap p-y,ν.map p⟫_ℝ| ≤ ‖F.boundaryMap p-y‖^2 := by
  obtain ⟨q,rfl⟩ := hy
  have side (t : ℝ) (ht : |t| < s) :
      0 ≤ ‖F.boundaryMap p-F.boundaryMap q‖^2 + 2*t*⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ := by
    have near := F.toImmersedRegion.normalTube_isNearest ν tube p t ht q
    rw [F.toImmersedRegion.normalTube_dist,dist_eq_norm] at near
    change |t| ≤ ‖F.boundaryMap p + t • ν.map p - F.boundaryMap q‖ at near
    rw [add_sub_right_comm] at near
    have sq := sq_le_sq' (by linarith [abs_nonneg t, norm_nonneg (F.boundaryMap p-F.boundaryMap q+t • ν.map p)]) near
    rw [sq_abs,normal_shift_sq _ _ _ (ν.norm_one p)] at sq
    linarith
  have pos := side (3*a) (by rw [abs_of_pos (by positivity)]; linarith)
  have neg := side (-(3*a)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)
  rcases le_total 0 ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ with hp|hp
  · rw [abs_of_nonneg hp]; linarith
  · rw [abs_of_nonpos hp]; linarith

include tube in
theorem exists_tube_point {rim : Set (Ambient d)} (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) {x : Ambient d} (hx : infDist x rim < s) :
    ∃ (p : Boundary d) (n : ℝ), |n| < s ∧ WorkingCollar.normalTube F.toImmersedRegion ν (p,n) = x := by
  have hxb : x ∈ thickening s (range F.boundaryMap) :=
    thickening_subset_of_subset s hsub ((mem_thickening_iff_infDist_lt hne).mpr hx)
  let q := F.toImmersedRegion.normalTubeCoordinates ν tube ⟨x,hxb⟩
  exact ⟨q.val.1,q.val.2,abs_lt.mpr q.property.2,
    F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨x,hxb⟩⟩

/-- At a point of the tube near the rim: the chord estimate for the
displacement `w` from the nearest rim point to the foot, the squared distance
in terms of `w`, and the differential of the trench function. -/
theorem tube_point_data {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (p : Boundary d) (n : ℝ) (hn : |n| < s)
    (hx : infDist (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) rim < s) :
    ∃ w : Ambient d, 6*a*|⟪w,ν.map p⟫_ℝ| ≤ ‖w‖^2 ∧
      infDist (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) rim ^ 2 =
        ‖w‖^2 + 2*n*⟪w,ν.map p⟫_ℝ + n^2 ∧
      HasFDerivAt (trenchFunction F ν tube rim a)
        (innerSL ℝ ((2:ℝ) • (w + (n-a/2) • ν.map p)))
        (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) := by
  let x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n)
  have hxr : x ∈ thickening s rim := (mem_thickening_iff_infDist_lt hrim).mpr hx
  let y := (NearestPoint.map hcompact s ⟨x,hxr⟩).val
  let w := F.boundaryMap p-y
  let N := ν.map p
  have unit : ‖N‖ = 1 := ν.norm_one p
  have chord : 6*a*|⟪w,N⟫_ℝ| ≤ ‖w‖^2 :=
    boundary_chord F ν tube p (hsub (NearestPoint.map hcompact s ⟨x,hxr⟩).property) ha hs
  have disp : x-y = w+n • N := add_sub_right_comm _ _ _
  have dst : ‖w+n • N‖ = infDist x rim := by
    rw [← disp,← dist_eq_norm]
    exact NearestPoint.map_dist hcompact s ⟨x,hxr⟩
  let v := (2:ℝ) • (w + (n-a/2) • N)
  have deriv : HasFDerivAt (trenchFunction F ν tube rim a) (innerSL ℝ v) x := by
    have D := ((NearestPoint.hasFDerivAt_infDist_sq hcompact s reach hxr).sub
      ((F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn).const_mul a)).add_const (a^2/4)
    have differential : innerSL ℝ v = (2:ℝ) • innerSL ℝ (x-y) - a • innerSL ℝ N := by
      ext z
      simp only [v, sub_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, inner_add_left, smul_eq_mul, disp]
      ring
    rw [differential]
    exact D
  refine ⟨w,chord,?_,deriv⟩
  change infDist x rim ^ 2 = _
  rw [← dst,normal_shift_sq _ _ _ unit]

private theorem hasFDerivAt_seamWall {rim : Set (Ambient d)} {a : ℝ} {x : Ambient d}
    {Q' : Ambient d →L[ℝ] ℝ} (h : HasFDerivAt (trenchFunction F ν tube rim a) Q' x) :
    HasFDerivAt (seamWall F ν tube rim a) (a⁻¹ • -Q') x := by
  have h' := (h.const_sub (a^2/16)).const_mul a⁻¹
  have e : seamWall F ν tube rim a =
      fun y => a⁻¹ * (a^2/16 - trenchFunction F ν tube rim a y) := by
    funext y; rw [seamWall, div_eq_inv_mul]
  rw [e]; exact h'

private theorem hasFDerivAt_seamTop {a : ℝ} {x : Ambient d} {h' : Ambient d →L[ℝ] ℝ}
    (h : HasFDerivAt (F.signedNormalHeight ν tube) h' x) :
    HasFDerivAt (seamTop F ν tube a) h' x := h.sub_const (a/2)

/-! ### The gradient on the patch -/

/-- The strip inequality in scaled form. `A` is the scaled normal component of
the gradient, `β` the weight of the flank, `W` the squared chord and `k` its
normal component. -/
private theorem strip_gradient_algebra {a β A W k : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β)
    (hA0 : 0 ≤ A) (hA : a ≤ A + a*β) (hW : a^2/20 ≤ W) (hk : k ≤ 3*a/160) :
    a^2/9 ≤ 4*β^2*W - 4*β*A*k + A^2 := by
  have h1 : β^2*a^2/5 ≤ 4*β^2*W := by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hW)]
  have h2 : -(3*a/40*(β*A)) ≤ -(4*β*A*k) := by
    nlinarith [mul_nonneg (mul_nonneg hβ0 hA0) (sub_nonneg.mpr hk)]
  have h3 : a^2/9 ≤ A^2 - 3*a/40*(β*A) + β^2*a^2/5 := by
    nlinarith [sq_nonneg (83/80*(A - 3*a/80*β) - 1271/6400*a*β),
      mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A + a*β + a by nlinarith), sq_nonneg a]
  linarith

/-- In the strip the squared chord is comparable to `a²` and its normal
component is small. Here `K` bounds the normal component of the chord. -/
private theorem strip_chord_bounds {a n W k K : ℝ} (ha : 0 < a) (hK : |k| ≤ K)
    (chord : 6*a*K ≤ W) (nlow : a/2 - a/16 ≤ n) (nhigh : n ≤ a/2)
    (level1 : a^2/16 ≤ W + 2*n*k + (n-a/2)^2)
    (level2 : W + 2*n*k + (n-a/2)^2 ≤ a^2/16 + a^2/32) :
    a^2/20 ≤ W ∧ k ≤ 3*a/160 := by
  obtain ⟨klow,khigh⟩ := abs_le.mp hK
  have K0 : 0 ≤ K := (abs_nonneg k).trans hK
  have small : (n-a/2)^2 ≤ a^2/256 :=
    calc (n-a/2)^2 ≤ (a/16)^2 := sq_le_sq' (by linarith) (by linarith)
      _ = a^2/256 := by ring
  have p1 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K - k by linarith)
  have p2 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K + k by linarith)
  have p3 := mul_nonneg (show 0 ≤ a - 2*n by linarith) K0
  have pair1 : 6*(2*n*k) ≤ W := by linarith
  have pair2 : -W ≤ 6*(2*n*k) := by linarith
  have Wlow : a^2/20 ≤ W := by linarith [sq_nonneg a]
  have Whigh : W ≤ 9*a^2/80 := by linarith [sq_nonneg (n-a/2)]
  refine ⟨Wlow,?_⟩
  by_contra! bad
  nlinarith [mul_pos ha (sub_pos.mpr bad)]

omit [NeZero d] in
/-- The convex combination of the two branch gradients has norm at least one
third throughout the strip. -/
private theorem strip_gradient_norm {a n θ : ℝ} {w N : Ambient d} (ha : 0 < a)
    (unit : ‖N‖ = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (chord : 6*a*|⟪w,N⟫_ℝ| ≤ ‖w‖^2) (nlow : a/2 - a/16 ≤ n) (nhigh : n ≤ a/2)
    (level1 : a^2/16 ≤ ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2)
    (level2 : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2 ≤ a^2/16 + a^2/32) :
    1/3 ≤ ‖θ • innerSL ℝ N + (1-θ) • a⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-a/2) • N))‖ := by
  obtain ⟨Wlow,kbound⟩ := strip_chord_bounds ha le_rfl chord nlow nhigh level1 level2
  have hβ0 : 0 ≤ 1-θ := by linarith
  have hAlow : θ*a ≤ θ*a - 2*(1-θ)*(n-a/2) := by
    nlinarith [mul_nonneg hβ0 (show 0 ≤ a/2-n by linarith)]
  have core := strip_gradient_algebra ha hβ0 ((mul_nonneg hθ0 ha.le).trans hAlow)
    (show a ≤ θ*a - 2*(1-θ)*(n-a/2) + a*(1-θ) by linarith) Wlow kbound
  have form : θ • innerSL ℝ N + (1-θ) • a⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-a/2) • N)) =
      innerSL ℝ (a⁻¹ • ((-(2*(1-θ))) • w + (θ*a - 2*(1-θ)*(n-a/2)) • N)) := by
    ext z
    simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
      real_inner_smul_left, inner_add_left, smul_eq_mul]
    field_simp
    ring
  rw [form,innerSL_apply_norm,norm_smul,norm_inv,Real.norm_of_nonneg ha.le,inv_mul_eq_div,
    le_div_iff₀ ha]
  have expand : ‖(-(2*(1-θ))) • w + (θ*a - 2*(1-θ)*(n-a/2)) • N‖^2 =
      4*(1-θ)^2*‖w‖^2 - 4*(1-θ)*(θ*a - 2*(1-θ)*(n-a/2))*⟪w,N⟫_ℝ +
        (θ*a - 2*(1-θ)*(n-a/2))^2 := by
    rw [normal_shift_sq _ _ _ unit,norm_smul,real_inner_smul_left,mul_pow,Real.norm_eq_abs,
      sq_abs]
    ring
  have : (1/3*a)^2 ≤ ‖(-(2*(1-θ))) • w + (θ*a - 2*(1-θ)*(n-a/2)) • N‖^2 := by
    rw [expand]; linarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp this

/-- The rounded function is differentiable near the rim, with differential the
convex combination of the two branch differentials. -/
theorem hasFDerivAt_roundedTrench {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) {x : Ambient d} (hx : infDist x rim < s) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (seamWall F ν tube rim a x + c*a ≤ seamTop F ν tube a x → θ = 1) ∧
      (seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x → θ = 0) ∧
      HasFDerivAt (roundedTrench F ν tube rim a c)
        (θ • fderiv ℝ (seamTop F ν tube a) x + (1-θ) • fderiv ℝ (seamWall F ν tube rim a) x) x := by
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hx
  obtain ⟨w,-,-,dQ⟩ := tube_point_data F ν tube hcompact hrim hsub reach curv ha hs p n hn hx
  have du := hasFDerivAt_seamTop F ν tube (a:=a)
    (F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn)
  have dv := hasFDerivAt_seamWall F ν tube dQ
  have hε : 0 < c*a := mul_pos hc0 ha
  refine ⟨_,smoothMaxWeight_nonneg _ _ _,smoothMaxWeight_le_one _ _ _,
    smoothMaxWeight_of_le hε,smoothMaxWeight_of_ge hε,?_⟩
  rw [du.fderiv,dv.fderiv]
  exact hasFDerivAt_smoothMax_comp hε.ne' du dv

/-- The gradient of the rounded function has norm at least one third at every
point of the patch: one on the top collar, at least one third on the flank by
the wall estimate, and at least one third in the transition strip. -/
theorem rounded_trench_gradient {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32) {x : Ambient d}
    (hx : x ∈ roundedTrenchPatch F ν tube rim a c) :
    1/3 ≤ ‖fderiv ℝ (roundedTrench F ν tube rim a c) x‖ := by
  obtain ⟨level,close⟩ := hx
  have hxs : infDist x rim < s := by linarith
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hxs
  obtain ⟨w,chord,dsq,dQ⟩ :=
    tube_point_data F ν tube hcompact hrim hsub reach curv ha hs p n hn hxs
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  have du := hasFDerivAt_seamTop F ν tube (a:=a)
    (F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn)
  have dv := hasFDerivAt_seamWall F ν tube dQ
  have hε : 0 < c*a := mul_pos hc0 ha
  have df : HasFDerivAt (roundedTrench F ν tube rim a c) _ _ := hasFDerivAt_smoothMax_comp hε.ne' du dv
  set x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n) with hxdef
  set N := ν.map p with hN
  set u := seamTop F ν tube a x with hu
  set v := seamWall F ν tube rim a x with hv
  set θ := smoothMaxWeight (c*a) u v with hθ
  have unit : ‖N‖ = 1 := ν.norm_one p
  have hu' : u = n - a/2 := by rw [hu,seamTop,height]
  have hv' : v*a = a^2/16 - (‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - a*n + a^2/4) := by
    rw [hv,seamWall,trenchFunction,height,dsq,div_mul_cancel₀ _ ha.ne']
  change smoothMax (c*a) u v = 0 at level
  rw [df.fderiv]
  rcases le_or_gt (v + c*a) u with top | notTop
  · rw [hθ,smoothMaxWeight_of_le hε top,one_smul,sub_self,zero_smul,add_zero,
      innerSL_apply_norm,unit]
    norm_num
  rcases le_or_gt (u + c*a) v with flank | notFlank
  · have hv0 : v = 0 := by rw [← level,smoothMax_of_ge hε flank]
    have wall : trenchFunction F ν tube rim a x = a^2/16 := by
      have h := hv0
      rw [hv,seamWall,div_eq_zero_iff] at h
      rcases h with h | h
      · linarith
      · exact absurd h ha.ne'
    have below : n ≤ a/2 := by linarith
    have est := (trench_wall_estimates F ν tube hcompact hrim hsub reach curv ha hs p hn below wall).2.2.1
    rw [dQ.fderiv] at est
    rw [hθ,smoothMaxWeight_of_ge hε flank,zero_smul,zero_add,sub_zero,one_smul,norm_smul,norm_neg,
      norm_inv,Real.norm_of_nonneg ha.le,inv_mul_eq_div,le_div_iff₀ ha]
    linarith
  · have hu0 : u ≤ 0 := level ▸ le_smoothMax_left hε u v
    have hv0 : v ≤ 0 := level ▸ le_smoothMax_right hε u v
    have hvl : -(c*a) ≤ v := by
      have := smoothMax_le_add hε notTop.le
      linarith
    have hca : c*a ≤ a/32 := by nlinarith
    have va0 : v*a ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hv0) ha.le]
    have val : -(a^2/32) ≤ v*a := by
      nlinarith [mul_le_mul_of_nonneg_right hvl ha.le,mul_le_mul_of_nonneg_right hca ha.le]
    have e : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2 = ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - a*n + a^2/4 := by
      ring
    exact strip_gradient_norm ha unit (smoothMaxWeight_nonneg _ _ _) (smoothMaxWeight_le_one _ _ _)
      chord (by linarith) (by linarith) (by rw [e]; linarith) (by rw [e]; linarith)

/-! ### Relation to the unrounded flank and top -/

/-- Where the flank branch is active, the patch is the original flank. -/
theorem roundedTrenchPatch_flank_branch {rim : Set (Ambient d)} (hrim : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c)
    {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c)
    (h : seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x) :
    x ∈ trenchFlank F ν tube rim a := by
  obtain ⟨level,close⟩ := hx
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub (show infDist x rim < s by linarith)
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  rw [roundedTrench_eq_seamWall F ν tube ha hc0 h] at level
  have hc : 0 < c*a := mul_pos hc0 ha
  refine ⟨?_,p,n,hn,?_,rfl⟩
  · rw [seamWall,div_eq_zero_iff] at level
    rcases level with l | l
    · linarith
    · exact absurd l ha.ne'
  · rw [level,seamTop,height] at h
    linarith

/-- The original flank below the strip lies on the patch. -/
theorem trenchFlank_subset_roundedTrenchPatch {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ trenchFlank F ν tube rim a)
    (below : F.signedNormalHeight ν tube x ≤ a/2 - c*a) :
    x ∈ roundedTrenchPatch F ν tube rim a c := by
  obtain ⟨level,p,n,hn,top,rfl⟩ := hx
  have est := trench_wall_estimates F ν tube hcompact hrim hsub reach curv ha hs p hn top level
  have wall : seamWall F ν tube rim a (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) = 0 := by
    rw [seamWall,level,sub_self,zero_div]
  refine ⟨?_,est.2.1⟩
  rw [roundedTrench_eq_seamWall F ν tube ha hc0 (by rw [wall,seamTop]; linarith),wall]

/-- The top face beyond the strip, within the cutoff, lies on the patch. -/
theorem top_subset_roundedTrenchPatch {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (top : F.signedNormalHeight ν tube x = a/2)
    (outside : a^2/16 + c*a^2 ≤ trenchFunction F ν tube rim a x)
    (close : infDist x rim < 3*a/4) :
    x ∈ roundedTrenchPatch F ν tube rim a c := by
  have hu : seamTop F ν tube a x = 0 := by rw [seamTop,top,sub_self]
  have hv : seamWall F ν tube rim a x + c*a ≤ 0 := by
    rw [seamWall,← le_neg_iff_add_nonpos_right,div_le_iff₀ ha]
    nlinarith
  refine ⟨?_,close⟩
  rw [roundedTrench_eq_seamTop F ν tube ha hc0 (by rw [hu]; exact hv),hu]

/-- Where the top branch is active, the patch lies on the top face. -/
theorem roundedTrenchPatch_top_branch {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c)
    (h : seamWall F ν tube rim a x + c*a ≤ seamTop F ν tube a x) :
    F.signedNormalHeight ν tube x = a/2 := by
  have level := hx.1
  rw [roundedTrench_eq_seamTop F ν tube ha hc0 h,seamTop] at level
  linarith

/-! ### The normal tube of the patch -/

/-- Differentiability and Lipschitz control of both branches on a half-reach
ball centered on the rim. -/
theorem branch_control_on_ball {rim : Set (Ambient d)} (hc : IsCompact rim)
    (reach : HasReach rim s) (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (p : Boundary d) (hp : F.boundaryMap p ∈ rim) :
    let B := closedBall (F.boundaryMap p) (s/2)
    let h := F.signedNormalHeight ν tube
    let f := trenchFunction F ν tube rim a
    (∀ z ∈ B, DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z‖ = 1 ∧ DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z‖ ≤ 2 * infDist z rim + a) ∧
    (∀ z ∈ B, ∀ w ∈ B, ‖fderiv ℝ h z - fderiv ℝ h w‖ ≤ 2/s * ‖z-w‖) ∧
    (∀ z ∈ B, ∀ w ∈ B, ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ 3 * ‖z-w‖) := by
  intro B h f
  have spos : 0 < s := by linarith
  have inRim : B ⊆ cthickening (s/2) rim := fun z hz =>
    mem_cthickening_of_dist_le z (F.boundaryMap p) (s/2) rim hp hz
  have inSphere := (F.boundary_closedBall_half_signedHeight_control ν tube spos p).1
  let q (z : Ambient d) := infDist z rim ^ 2
  have hq (z) (hz : z ∈ B) := NearestPoint.hasFDerivAt_infDist_sq hc s reach
    (cthickening_subset_thickening' spos (by linarith : s/2<s) rim (inRim hz))
  have hh (z) (hz : z ∈ B) : HasFDerivAt h (fderiv ℝ h z) z :=
    (F.hasFDerivAt_signedNormalHeight ν tube curv (inSphere hz)).differentiableAt.hasFDerivAt
  have unit (z) (hz : z ∈ B) : ‖fderiv ℝ h z‖ = 1 :=
    F.norm_fderiv_signedNormalHeight ν tube curv (inSphere hz)
  have pair (z) (hz : z ∈ B) : HasFDerivAt f (fderiv ℝ q z - a • fderiv ℝ h z) z :=
    ((hq z hz).differentiableAt.hasFDerivAt.sub ((hh z hz).const_mul a)).add_const _
  have Lq := NearestPoint.lipschitzOnWith_fderiv_infDist_sq hc s spos reach
  have Lh := F.lipschitzOnWith_fderiv_signedNormalHeight_boundary_ball ν tube curv spos p
  have hbd (z) (hz : z ∈ B) (w) (hw : w ∈ B) : ‖fderiv ℝ h z - fderiv ℝ h w‖ ≤ 2/s * ‖z-w‖ := by
    have bd := Lh.dist_le_mul z hz w hw
    rwa [dist_eq_norm,dist_eq_norm] at bd
  refine ⟨fun z hz => ⟨(hh z hz).differentiableAt,unit z hz,(pair z hz).differentiableAt,?_⟩,hbd,?_⟩
  · rw [(pair z hz).fderiv]
    refine (norm_sub_le _ _).trans ?_
    have hzr := cthickening_subset_thickening' spos (by linarith : s/2<s) rim (inRim hz)
    have nq : ‖fderiv ℝ q z‖ = 2 * infDist z rim := by
      have e : fderiv ℝ q z = (2:ℝ) • innerSL ℝ (z-(NearestPoint.map hc s ⟨z,hzr⟩).val) :=
        (hq z hz).fderiv
      rw [e,norm_smul,innerSL_apply_norm,Real.norm_of_nonneg (by norm_num),← dist_eq_norm,
        NearestPoint.map_dist hc s ⟨z,hzr⟩]
    rw [nq,norm_smul,unit z hz,Real.norm_of_nonneg ha.le,mul_one]
  · intro z hz w hw
    rw [(pair z hz).fderiv,(pair w hw).fderiv]
    have rearrange : (fderiv ℝ q z - a • fderiv ℝ h z) - (fderiv ℝ q w - a • fderiv ℝ h w) =
        (fderiv ℝ q z - fderiv ℝ q w) - a • (fderiv ℝ h z - fderiv ℝ h w) := by rw [smul_sub]; abel
    rw [rearrange]
    have qbd := Lq.dist_le_mul z (inRim hz) w (inRim hw)
    change dist (fderiv ℝ q z) (fderiv ℝ q w) ≤ 2 * dist z w at qbd
    rw [dist_eq_norm,dist_eq_norm] at qbd
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    have scale : a*(2/s) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ spos]; linarith
    nlinarith [mul_le_mul_of_nonneg_left (hbd z hz w hw) ha.le,
      mul_le_mul_of_nonneg_right scale (norm_nonneg (z-w))]

/-- The differential of the convex rounding varies at controlled speed
along short chords starting near the rim, including off its zero level. -/
theorem roundedTrench_fderiv_segment_bound {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ}
    (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) {x y : Ambient d}
    (nearRim : infDist x rim < 3*a/4) (chordLen : ‖y-x‖ ≤ a/16) :
    let f := roundedTrench F ν tube rim a c
    ∀ z∈segment ℝ x y, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ (64/(c*a)+3/a)*‖y-x‖ := by
  intro f
  have hε := mul_pos hc0 ha
  obtain ⟨z,hz,near⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨p,rfl⟩ := hsub hz
  let B := closedBall (F.boundaryMap p) (s/2)
  have xm : x ∈ B := by change dist x _ ≤ s/2; linarith [nearRim]
  have ym : y ∈ B := by
    change dist y _ ≤ s/2
    have := dist_triangle y x (F.boundaryMap p)
    rw [dist_eq_norm y x] at this
    linarith [nearRim]
  obtain ⟨pt,Lh,LQ⟩ := branch_control_on_ball F ν tube hc reach curv ha hs p hz
  have seg : segment ℝ x y ⊆ B := (convex_closedBall (F.boundaryMap p) (s/2)).segment_subset xm ym
  have du (z) (hz : z ∈ B) := hasFDerivAt_seamTop F ν tube (a:=a) (pt z hz).1.hasFDerivAt
  have dv (z) (hz : z ∈ B) := hasFDerivAt_seamWall F ν tube (pt z hz).2.2.1.hasFDerivAt
  have df (z) (hz : z ∈ B) : HasFDerivAt f _ z := hasFDerivAt_smoothMax_comp hε.ne' (du z hz) (dv z hz)
  have slopeTop (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (F.signedNormalHeight ν tube) z‖ ≤ 1 := ((pt z (seg hz)).2.1).le
  have slopeWall (z) (hz : z ∈ segment ℝ x y) :
      ‖a⁻¹ • -fderiv ℝ (trenchFunction F ν tube rim a) z‖ ≤ 3 := by
    have atx : ‖fderiv ℝ (trenchFunction F ν tube rim a) x‖ ≤ 5*a/2 := by
      linarith [(pt x xm).2.2.2,nearRim]
    have step := LQ z (seg hz) x xm
    have len := norm_sub_le_of_mem_segment hz
    have tri := norm_le_insert' (fderiv ℝ (trenchFunction F ν tube rim a) z)
      (fderiv ℝ (trenchFunction F ν tube rim a) x)
    rw [norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg ha.le,inv_mul_le_iff₀ ha]
    linarith
  have bound (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (64/(c*a)+3/a) * ‖y-x‖ := by
    have len := norm_sub_le_of_mem_segment hz
    have topStep : |seamTop F ν tube a z - seamTop F ν tube a x| ≤ 1 * ‖z-x‖ := by
      rw [← Real.norm_eq_abs]
      exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (du w (seg hw)).differentiableAt)
        (fun w hw => by rw [(du w (seg hw)).fderiv]; exact slopeTop w hw)
        (left_mem_segment ℝ x y) hz
    have wallStep : |seamWall F ν tube rim a z - seamWall F ν tube rim a x| ≤ 3 * ‖z-x‖ := by
      rw [← Real.norm_eq_abs]
      exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (dv w (seg hw)).differentiableAt)
        (fun w hw => by rw [(dv w (seg hw)).fderiv]; exact slopeWall w hw)
        (left_mem_segment ℝ x y) hz
    have topLip : ‖fderiv ℝ (F.signedNormalHeight ν tube) z -
        fderiv ℝ (F.signedNormalHeight ν tube) x‖ ≤ 3/a * ‖z-x‖ := by
      refine (Lh z (seg hz) x xm).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_div_iff₀ (by linarith) ha]
      linarith
    have wallLip : ‖a⁻¹ • -fderiv ℝ (trenchFunction F ν tube rim a) z -
        a⁻¹ • -fderiv ℝ (trenchFunction F ν tube rim a) x‖ ≤ 3/a * ‖z-x‖ := by
      rw [← smul_sub,← neg_sub',norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg ha.le,
        inv_mul_le_iff₀ ha]
      have := LQ z (seg hz) x xm
      have e : a * (3/a * ‖z-x‖) = 3 * ‖z-x‖ := by field_simp
      rw [e]
      exact this
    have key := norm_smoothMax_fderiv_sub_le hε (du x xm) (dv x xm) (du z (seg hz)) (dv z (seg hz))
      topStep wallStep (slopeTop z hz) (slopeWall z hz) topLip wallLip
    have e : (4/(c*a)*(1+3)^2 + 3/a) = 64/(c*a)+3/a := by ring
    rw [e] at key
    exact key.trans (mul_le_mul_of_nonneg_left len (by positivity))
  exact fun z hz => ⟨(df z (seg hz)).differentiableAt,bound z hz⟩

/-- Normal lines from distinct points of the rounded patch have no collision
at depth less than `c·a/400`. The patch contains the rounded seam together
with the flank below it and the adjacent collar of the top face. -/
theorem rounded_trench_tube_injective {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/32) :
    let f := roundedTrench F ν tube rim a c
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal f v.1)
      (roundedTrenchPatch F ν tube rim a c ×ˢ Ioo (-(c*a/400)) (c*a/400)) := by
  intro f
  have hε : 0 < c*a := mul_pos hc0 ha
  have grad {x} (hx : x ∈ roundedTrenchPatch F ν tube rim a c) : 1/3 ≤ ‖fderiv ℝ f x‖ :=
    rounded_trench_gradient F ν tube hc hne hsub reach curv ha hs hc0 hc1 hx
  apply normalOffset_injOn_of_short_chord_bound (C:=3*(64/(c*a)+3/a)) _ (by positivity)
  · have e : 2*(c*a/400)*(3*(64/(c*a)+3/a)) = (384+18*c)/400 := by field_simp; ring
    rw [e,div_lt_one (by norm_num)]
    linarith
  · intro x hx
    exact SmoothLevel.norm_normal f (lt_of_lt_of_le (by norm_num) (grad hx))
  intro x hx y hy short
  have chordLen : ‖y-x‖ ≤ a/16 := by
    rw [← dist_eq_norm,dist_comm]
    nlinarith
  have estimates := roundedTrench_fderiv_segment_bound F ν tube hc hne hsub reach curv ha hs hc0 hx.2 chordLen
  have bound := fun z hz => (estimates z hz).2
  let D := fderiv ℝ f
  have deriv (z) (hz : z ∈ segment ℝ x y) : HasFDerivWithinAt (fun u => f u - D x u)
      (D z - D x) (segment ℝ x y) z :=
    ((estimates z hz).1.hasFDerivAt.sub (D x).hasFDerivAt).hasFDerivWithinAt
  have taylor := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le deriv bound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have lx : f x = 0 := hx.1
  have ly : f y = 0 := hy.1
  have algebra : f y - D x y - (f x - D x x) = -(D x (y-x)) := by rw [lx,ly,map_sub]; ring
  change ‖f y - D x y - (f x - D x x)‖ ≤ _ at taylor
  rw [algebra,norm_neg,Real.norm_eq_abs] at taylor
  rw [SmoothLevel.normal,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    SmoothLevel.norm_scalarGradient,SmoothLevel.inner_scalarGradient]
  have inv := inv_anti₀ (by norm_num : (0:ℝ)<1/3) (grad hx)
  calc
    _ ≤ (1/3)⁻¹ * ((64/(c*a)+3/a) * ‖y-x‖ * ‖y-x‖) := mul_le_mul inv taylor (abs_nonneg _) (by positivity)
    _ = _ := by ring
end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.hasFDerivAt_roundedTrench,
      ``ExtendibilityPaper.SectionNine.StandardMerging.rounded_trench_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrenchPatch_flank_branch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.trenchFlank_subset_roundedTrenchPatch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.top_subset_roundedTrenchPatch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrenchPatch_top_branch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.rounded_trench_tube_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
