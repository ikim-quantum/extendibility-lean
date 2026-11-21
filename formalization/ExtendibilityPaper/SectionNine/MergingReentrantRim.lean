import ExtendibilityPaper.SectionNine.MergingRoundedTrench
import ExtendibilityPaper.SectionNine.MergingReentrantRimLevel

/-!
# The rounded reentrant seam of the merging trench

On the attached side of the trench the material is locally the union of the
half-space above the top face and the complement of the trench. In the scaled
coordinates `u = height - a/2` and `v = (a²/16 - Q)/a` of the convex seam this
is the sign set `min (-u) v ≤ 0`, a corner of opening `3π/2`. Its rounding is
the sublevel of `smoothMin (c·a) (-u) v`, which is minus the smooth maximum of
`u` and `-v`. This is a different function from the convex rounding
`smoothMax (c·a) u v`, and its zero level is a different surface: the flank
below the strip, a fillet, and the part of the top face inside the trench.

For `0 < c ≤ 1/64` the gradient has norm at least one third on the whole level
within distance `3a/4` of the rim. Neither this bound nor any regularity of
the rounded function is assumed. In the strip the level condition confines
`u` to `(-2ca, 0]` and `v` to `[0, ca]`, and the chord estimate of the
embedded tube controls the pairing of the two branch gradients. The
differential is Lipschitz with constant `64/(ca) + 3/a` along chords of
length `a/16`, the normal offsets are injective through depth `ca/400` on both
sides, and the function has the sign of the offset there.

-/
noncomputable section
open Set Metric
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The rounded defining function of the reentrant corner at transition width
`c·a`; nonpositive on the material. -/
def reentrantTrench (rim : Set (Ambient d)) (a c : ℝ) (x : Ambient d) : ℝ :=
  smoothMin (c*a) (-seamTop F ν tube a x) (seamWall F ν tube rim a x)

/-- The flank, the fillet, and the part of the top face inside the trench. -/
def reentrantTrenchPatch (rim : Set (Ambient d)) (a c : ℝ) : Set (Ambient d) :=
  {x | reentrantTrench F ν tube rim a c x = 0 ∧ infDist x rim < 3*a/4}

/-- The part of the patch within height `c₁·a` of the top face. -/
def reentrantSeamPatch (rim : Set (Ambient d)) (a c c₁ : ℝ) : Set (Ambient d) :=
  {x | x ∈ reentrantTrenchPatch F ν tube rim a c ∧ |seamTop F ν tube a x| ≤ c₁*a}

theorem reentrantSeamPatch_subset (rim : Set (Ambient d)) (a c c₁ : ℝ) :
    reentrantSeamPatch F ν tube rim a c c₁ ⊆ reentrantTrenchPatch F ν tube rim a c :=
  fun _ h => h.1

/-- The reentrant function is minus the smooth maximum of the top function
and the reflected wall function. -/
theorem reentrantTrench_eq_neg_smoothMax (rim : Set (Ambient d)) (a c : ℝ) (x : Ambient d) :
    reentrantTrench F ν tube rim a c x =
      -smoothMax (c*a) (seamTop F ν tube a x) (-seamWall F ν tube rim a x) :=
  smoothMin_neg_left _ _ _

/-! ### Agreement with the two branches outside the strip -/

theorem reentrantTrench_eq_neg_seamTop {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d}
    (h : -seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x) :
    reentrantTrench F ν tube rim a c x = -seamTop F ν tube a x :=
  smoothMin_of_le (mul_pos hc0 ha) h

theorem reentrantTrench_eq_seamWall {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d}
    (h : seamWall F ν tube rim a x + c*a ≤ -seamTop F ν tube a x) :
    reentrantTrench F ν tube rim a c x = seamWall F ν tube rim a x :=
  smoothMin_of_ge (mul_pos hc0 ha) h

/-- On the level the point is on or below the top face and in the closed
trench. -/
theorem reentrantTrench_level_signs {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (level : reentrantTrench F ν tube rim a c x = 0) :
    seamTop F ν tube a x ≤ 0 ∧ 0 ≤ seamWall F ν tube rim a x := by
  obtain ⟨h1, h2⟩ := nonneg_of_smoothMin_eq_zero (mul_pos hc0 ha) level
  exact ⟨by linarith, h2⟩

/-- Where a point of the level sees both branches, both scaled coordinates
are of the order of the transition width. -/
theorem reentrantTrench_mixed_bounds {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (level : reentrantTrench F ν tube rim a c x = 0)
    (notTop : seamWall F ν tube rim a x < -seamTop F ν tube a x + c*a)
    (notFlank : -seamTop F ν tube a x < seamWall F ν tube rim a x + c*a) :
    -(2*(c*a)) < seamTop F ν tube a x ∧ seamTop F ν tube a x ≤ 0 ∧
      0 ≤ seamWall F ν tube rim a x ∧ seamWall F ν tube rim a x ≤ c*a := by
  have hε := mul_pos hc0 ha
  obtain ⟨hu, hv⟩ := reentrantTrench_level_signs F ν tube ha hc0 level
  have low := sub_le_smoothMin hε notTop.le
  change _ ≤ reentrantTrench F ν tube rim a c x at low
  rw [level] at low
  exact ⟨by linarith, hu, hv, by linarith⟩

/-! ### Differentials of the two branches -/

private theorem seamTop_hasFDerivAt {a : ℝ} {x : Ambient d} {h' : Ambient d →L[ℝ] ℝ}
    (h : HasFDerivAt (F.signedNormalHeight ν tube) h' x) :
    HasFDerivAt (seamTop F ν tube a) h' x := h.sub_const (a/2)

private theorem seamWall_hasFDerivAt {rim : Set (Ambient d)} {a : ℝ} {x : Ambient d}
    {Q' : Ambient d →L[ℝ] ℝ} (h : HasFDerivAt (trenchFunction F ν tube rim a) Q' x) :
    HasFDerivAt (seamWall F ν tube rim a) (a⁻¹ • -Q') x := by
  have h' := (h.const_sub (a^2/16)).const_mul a⁻¹
  have e : seamWall F ν tube rim a =
      fun y => a⁻¹ * (a^2/16 - trenchFunction F ν tube rim a y) := by
    funext y; rw [seamWall, div_eq_inv_mul]
  rw [e]; exact h'

/-- The rounded function is differentiable near the rim. Its differential is
the convex combination of minus the top differential and the wall
differential. -/
theorem hasFDerivAt_reentrantTrench {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) {x : Ambient d} (hx : infDist x rim < s) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (-seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x → θ = 1) ∧
      (seamWall F ν tube rim a x + c*a ≤ -seamTop F ν tube a x → θ = 0) ∧
      HasFDerivAt (reentrantTrench F ν tube rim a c)
        (θ • -fderiv ℝ (seamTop F ν tube a) x + (1-θ) • fderiv ℝ (seamWall F ν tube rim a) x) x := by
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hx
  obtain ⟨w,-,-,dQ⟩ := tube_point_data F ν tube hcompact hrim hsub reach curv ha hs p n hn hx
  have du := seamTop_hasFDerivAt F ν tube (a:=a)
    (F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn)
  have dv := seamWall_hasFDerivAt F ν tube dQ
  have hε : 0 < c*a := mul_pos hc0 ha
  set x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n)
  refine ⟨smoothMaxWeight (c*a) (seamTop F ν tube a x) (-seamWall F ν tube rim a x),
    smoothMaxWeight_nonneg _ _ _,smoothMaxWeight_le_one _ _ _,
    fun h => smoothMaxWeight_of_le hε (by linarith),
    fun h => smoothMaxWeight_of_ge hε (by linarith),?_⟩
  rw [du.fderiv,dv.fderiv]
  exact hasFDerivAt_smoothMin_neg_comp hε.ne' du dv

/-! ### The gradient on the patch -/

omit [NeZero d] in
private theorem shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖ = 1) :
    ‖w + t • N‖^2 = ‖w‖^2 + 2*t*⟪w,N⟫_ℝ + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hN, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- In the reentrant strip the level lies slightly inside the trench. The
squared chord is still comparable to `a²` and its normal component is small.
Here `K` bounds the normal component of the chord. -/
private theorem reentrant_strip_chord_bounds {a n W k K : ℝ} (ha : 0 < a) (hK : |k| ≤ K)
    (chord : 6*a*K ≤ W) (nlow : a/2 - a/32 ≤ n) (nhigh : n ≤ a/2)
    (level1 : a^2/16 - a^2/64 ≤ W + 2*n*k + (n-a/2)^2)
    (level2 : W + 2*n*k + (n-a/2)^2 ≤ a^2/16) :
    a^2/26 ≤ W ∧ |k| ≤ a/80 := by
  obtain ⟨klow,khigh⟩ := abs_le.mp hK
  have K0 : 0 ≤ K := (abs_nonneg k).trans hK
  have small : (n-a/2)^2 ≤ a^2/1024 :=
    calc (n-a/2)^2 ≤ (a/32)^2 := sq_le_sq' (by linarith) (by linarith)
      _ = a^2/1024 := by ring
  have p1 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K - k by linarith)
  have p2 := mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ K + k by linarith)
  have p3 := mul_nonneg (show 0 ≤ a - 2*n by linarith) K0
  have pair1 : 6*(2*n*k) ≤ W := by linarith
  have pair2 : -W ≤ 6*(2*n*k) := by linarith
  have Wlow : a^2/26 ≤ W := by linarith [sq_nonneg a]
  have Whigh : W ≤ 3*a^2/40 := by linarith [sq_nonneg (n-a/2)]
  refine ⟨Wlow,hK.trans ?_⟩
  by_contra! bad
  nlinarith [mul_pos ha (sub_pos.mpr bad)]

/-- The strip inequality in scaled form. `A` is the scaled normal component
of the gradient, which may now vanish or change sign, `β` the weight of the
flank, `W` the squared chord and `k` its normal component. -/
private theorem reentrant_strip_gradient_algebra {a β A W k : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β)
    (hA : a ≤ A + 17/16*a*β) (hW : a^2/26 ≤ W) (hk : |k| ≤ a/80) :
    a^2/9 ≤ 4*β^2*W + 4*β*A*k + A^2 := by
  have h1 : 2/13*(a*β)^2 ≤ 4*β^2*W := by
    nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hW)]
  have h2 : -(a/20 * (β * |A|)) ≤ 4*β*A*k := by
    have prod : |A * k| ≤ |A| * (a/80) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg A)
    have low := neg_abs_le (A * k)
    nlinarith [mul_nonneg hβ0 (show 0 ≤ A * k + |A| * (a/80) by linarith)]
  have h3 : a^2/9 ≤ A^2 - a/20 * (β * |A|) + 2/13*(a*β)^2 := by
    rcases le_total 0 A with pos | neg
    · rw [abs_of_nonneg pos]
      nlinarith [sq_nonneg (A - 103/640*(a*β)), sq_nonneg (a*β),
        mul_nonneg (sub_nonneg.mpr hA)
          (show 0 ≤ A + 17/16*a*β + a by nlinarith [mul_nonneg ha.le hβ0])]
    · rw [abs_of_nonpos neg]
      have hβ : a*(16/17) ≤ a*β := by linarith
      nlinarith [sq_nonneg (A + a * β/40),
        mul_self_le_mul_self (show 0 ≤ a*(16/17) by positivity) hβ, sq_nonneg a]
  linarith

omit [NeZero d] in
/-- The convex combination of minus the top gradient and the wall gradient
has norm at least one third throughout the reentrant strip. -/
private theorem reentrant_strip_gradient_norm {a n θ : ℝ} {w N : Ambient d} (ha : 0 < a)
    (unit : ‖N‖ = 1) (hθ1 : θ ≤ 1)
    (chord : 6*a*|⟪w,N⟫_ℝ| ≤ ‖w‖^2) (nlow : a/2 - a/32 ≤ n) (nhigh : n ≤ a/2)
    (level1 : a^2/16 - a^2/64 ≤ ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2)
    (level2 : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2 ≤ a^2/16) :
    1/3 ≤ ‖θ • -innerSL ℝ N + (1-θ) • a⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-a/2) • N))‖ := by
  obtain ⟨Wlow,kbound⟩ := reentrant_strip_chord_bounds ha le_rfl chord nlow nhigh level1 level2
  have hβ0 : 0 ≤ 1-θ := by linarith
  have hA : a ≤ θ*a + 2*(1-θ)*(n-a/2) + 17/16*a*(1-θ) := by
    nlinarith [mul_nonneg hβ0 (show 0 ≤ n - (a/2 - a/32) by linarith)]
  have core := reentrant_strip_gradient_algebra ha hβ0 hA Wlow kbound
  have form : θ • -innerSL ℝ N + (1-θ) • a⁻¹ • -innerSL ℝ ((2:ℝ) • (w + (n-a/2) • N)) =
      innerSL ℝ ((-a⁻¹) • ((2*(1-θ)) • w + (θ*a + 2*(1-θ)*(n-a/2)) • N)) := by
    ext z
    simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
      real_inner_smul_left, inner_add_left, smul_eq_mul]
    field_simp
    ring
  rw [form,innerSL_apply_norm,norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg ha.le,
    inv_mul_eq_div,le_div_iff₀ ha]
  have expand : ‖(2*(1-θ)) • w + (θ*a + 2*(1-θ)*(n-a/2)) • N‖^2 =
      4*(1-θ)^2*‖w‖^2 + 4*(1-θ)*(θ*a + 2*(1-θ)*(n-a/2))*⟪w,N⟫_ℝ +
        (θ*a + 2*(1-θ)*(n-a/2))^2 := by
    rw [shift_sq _ _ _ unit,norm_smul,real_inner_smul_left,mul_pow,Real.norm_eq_abs,
      sq_abs]
    ring
  have : (1/3*a)^2 ≤ ‖(2*(1-θ)) • w + (θ*a + 2*(1-θ)*(n-a/2)) • N‖^2 := by
    rw [expand]; linarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp this

/-- The gradient of the reentrant function has norm at least one third at
every point of the patch: one on the top face inside the trench, at least one
third on the flank by the wall estimate, and at least one third in the
transition strip. -/
theorem reentrant_trench_gradient {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/64) {x : Ambient d}
    (hx : x ∈ reentrantTrenchPatch F ν tube rim a c) :
    1/3 ≤ ‖fderiv ℝ (reentrantTrench F ν tube rim a c) x‖ := by
  obtain ⟨level,close⟩ := hx
  have hxs : infDist x rim < s := by linarith
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hxs
  obtain ⟨w,chord,dsq,dQ⟩ :=
    tube_point_data F ν tube hcompact hrim hsub reach curv ha hs p n hn hxs
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  have du := seamTop_hasFDerivAt F ν tube (a:=a)
    (F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn)
  have dv := seamWall_hasFDerivAt F ν tube dQ
  have hε : 0 < c*a := mul_pos hc0 ha
  have df : HasFDerivAt (reentrantTrench F ν tube rim a c) _ _ :=
    hasFDerivAt_smoothMin_neg_comp hε.ne' du dv
  have signs := reentrantTrench_level_signs F ν tube ha hc0 level
  set x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n) with hxdef
  set N := ν.map p with hN
  set u := seamTop F ν tube a x with hu
  set v := seamWall F ν tube rim a x with hv
  set θ := smoothMaxWeight (c*a) u (-v) with hθ
  have unit : ‖N‖ = 1 := ν.norm_one p
  have hu' : u = n - a/2 := by rw [hu,seamTop,height]
  have hv' : v*a = a^2/16 - (‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - a*n + a^2/4) := by
    rw [hv,seamWall,trenchFunction,height,dsq,div_mul_cancel₀ _ ha.ne']
  rw [df.fderiv]
  rcases le_or_gt (-u + c*a) v with top | notTop
  · rw [hθ,smoothMaxWeight_of_le hε (by linarith),one_smul,sub_self,zero_smul,add_zero,norm_neg,
      innerSL_apply_norm,unit]
    norm_num
  rcases le_or_gt (v + c*a) (-u) with flank | notFlank
  · have hv0 : v = 0 := by
      rw [← level]; exact (reentrantTrench_eq_seamWall F ν tube ha hc0 flank).symm
    have wall : trenchFunction F ν tube rim a x = a^2/16 := by
      have h := hv0
      rw [hv,seamWall,div_eq_zero_iff] at h
      rcases h with h | h
      · linarith
      · exact absurd h ha.ne'
    have below : n ≤ a/2 := by linarith
    have est := (trench_wall_estimates F ν tube hcompact hrim hsub reach curv ha hs p hn below wall).2.2.1
    rw [dQ.fderiv] at est
    rw [hθ,smoothMaxWeight_of_ge hε (by linarith),zero_smul,zero_add,sub_zero,one_smul,norm_smul,
      norm_neg,norm_inv,Real.norm_of_nonneg ha.le,inv_mul_eq_div,le_div_iff₀ ha]
    linarith
  · obtain ⟨ulow,uhigh,vlow,vhigh⟩ :=
      reentrantTrench_mixed_bounds F ν tube ha hc0 level notTop notFlank
    have hca : c*a ≤ a/64 := by nlinarith
    have va0 : 0 ≤ v*a := mul_nonneg vlow ha.le
    have val : v*a ≤ a^2/64 := by
      nlinarith [mul_le_mul_of_nonneg_right vhigh ha.le,mul_le_mul_of_nonneg_right hca ha.le]
    have e : ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + (n-a/2)^2 = ‖w‖^2 + 2*n*⟪w,N⟫_ℝ + n^2 - a*n + a^2/4 := by
      ring
    exact reentrant_strip_gradient_norm ha unit (smoothMaxWeight_le_one _ _ _) chord (by linarith) (by linarith)
      (by rw [e]; linarith) (by rw [e]; linarith)

/-! ### Relation to the unrounded flank and top -/

/-- A point near the rim on the trench level and not above the top face is a
point of the flank. -/
theorem mem_trenchFlank_of_near {rim : Set (Ambient d)} (hrim : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) {a : ℝ} {x : Ambient d} (hx : infDist x rim < s)
    (wall : trenchFunction F ν tube rim a x = a^2/16)
    (top : F.signedNormalHeight ν tube x ≤ a/2) : x ∈ trenchFlank F ν tube rim a := by
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub hx
  rw [F.signedNormalHeight_normalTube ν tube p n hn] at top
  exact ⟨wall,p,n,hn,top,rfl⟩

/-- Where the flank branch is active, the patch is the original flank. -/
theorem reentrantTrenchPatch_flank_branch {rim : Set (Ambient d)} (hrim : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c)
    {x : Ambient d} (hx : x ∈ reentrantTrenchPatch F ν tube rim a c)
    (h : seamWall F ν tube rim a x + c*a ≤ -seamTop F ν tube a x) :
    x ∈ trenchFlank F ν tube rim a := by
  obtain ⟨level,close⟩ := hx
  obtain ⟨p,n,hn,rfl⟩ := exists_tube_point F ν tube hrim hsub (show infDist x rim < s by linarith)
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  rw [reentrantTrench_eq_seamWall F ν tube ha hc0 h] at level
  have hc : 0 < c*a := mul_pos hc0 ha
  refine ⟨?_,p,n,hn,?_,rfl⟩
  · rw [seamWall,div_eq_zero_iff] at level
    rcases level with l | l
    · linarith
    · exact absurd l ha.ne'
  · rw [level,seamTop,height] at h
    linarith

/-- The original flank below the strip lies on the patch. -/
theorem trenchFlank_subset_reentrantTrenchPatch {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ trenchFlank F ν tube rim a)
    (below : F.signedNormalHeight ν tube x ≤ a/2 - c*a) :
    x ∈ reentrantTrenchPatch F ν tube rim a c := by
  obtain ⟨level,p,n,hn,top,rfl⟩ := hx
  have est := trench_wall_estimates F ν tube hcompact hrim hsub reach curv ha hs p hn top level
  have wall : seamWall F ν tube rim a (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) = 0 := by
    rw [seamWall,level,sub_self,zero_div]
  refine ⟨?_,est.2.1⟩
  rw [reentrantTrench_eq_seamWall F ν tube ha hc0 (by rw [wall,seamTop]; linarith),wall]

/-- The top face inside the trench beyond the strip, within the cutoff, lies
on the patch. -/
theorem top_subset_reentrantTrenchPatch {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (top : F.signedNormalHeight ν tube x = a/2)
    (inside : trenchFunction F ν tube rim a x ≤ a^2/16 - c*a^2)
    (close : infDist x rim < 3*a/4) :
    x ∈ reentrantTrenchPatch F ν tube rim a c := by
  have hu : seamTop F ν tube a x = 0 := by rw [seamTop,top,sub_self]
  have hv : c*a ≤ seamWall F ν tube rim a x := by
    rw [seamWall,le_div_iff₀ ha]
    nlinarith
  refine ⟨?_,close⟩
  rw [reentrantTrench_eq_neg_seamTop F ν tube ha hc0 (by rw [hu]; linarith),hu,neg_zero]

/-- Where the top branch is active, the patch lies on the top face. -/
theorem reentrantTrenchPatch_top_branch {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ reentrantTrenchPatch F ν tube rim a c)
    (h : -seamTop F ν tube a x + c*a ≤ seamWall F ν tube rim a x) :
    F.signedNormalHeight ν tube x = a/2 := by
  have level := hx.1
  rw [reentrantTrench_eq_neg_seamTop F ν tube ha hc0 h,seamTop] at level
  linarith

/-- The seam patch of relative height `2c` contains the entire transition
strip of the patch. -/
theorem mem_reentrantSeamPatch_of_mixed {rim : Set (Ambient d)} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) {x : Ambient d} (hx : x ∈ reentrantTrenchPatch F ν tube rim a c)
    (notTop : seamWall F ν tube rim a x < -seamTop F ν tube a x + c*a)
    (notFlank : -seamTop F ν tube a x < seamWall F ν tube rim a x + c*a) :
    x ∈ reentrantSeamPatch F ν tube rim a c (2*c) := by
  obtain ⟨ulow,uhigh,-,-⟩ := reentrantTrench_mixed_bounds F ν tube ha hc0 hx.1 notTop notFlank
  exact ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-! ### Regularity near the rim -/

/-- Along every chord of length at most `a/16` issuing from a point within
`3a/4` of the rim, the reentrant function is differentiable and its
differential is Lipschitz from the base point with constant
`64/(ca) + 3/a`. The base point and the chord need not lie on the level. -/
theorem reentrantTrench_fderiv_segment_bound {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) {x y : Ambient d}
    (hx : infDist x rim < 3*a/4) (hxy : ‖y-x‖ ≤ a/16) :
    let g := reentrantTrench F ν tube rim a c
    ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ 3 ∧
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ (64/(c*a)+3/a) * ‖z-x‖ := by
  intro g
  have hε : 0 < c*a := mul_pos hc0 ha
  obtain ⟨z₀,hz₀,near⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨p,rfl⟩ := hsub hz₀
  let B := closedBall (F.boundaryMap p) (s/2)
  have xm : x ∈ B := by change dist x _ ≤ s/2; linarith
  have ym : y ∈ B := by
    change dist y _ ≤ s/2
    have := dist_triangle y x (F.boundaryMap p)
    rw [dist_eq_norm y x] at this
    linarith
  obtain ⟨pt,Lh,LQ⟩ := branch_control_on_ball F ν tube hc reach curv ha hs p hz₀
  have seg : segment ℝ x y ⊆ B := (convex_closedBall (F.boundaryMap p) (s/2)).segment_subset xm ym
  have du (z) (hz : z ∈ B) := seamTop_hasFDerivAt F ν tube (a:=a) (pt z hz).1.hasFDerivAt
  have dv (z) (hz : z ∈ B) := seamWall_hasFDerivAt F ν tube (pt z hz).2.2.1.hasFDerivAt
  have nu (z) (hz : z ∈ B) : HasFDerivAt (fun y => -seamTop F ν tube a y)
      (-fderiv ℝ (F.signedNormalHeight ν tube) z) z := (du z hz).neg
  have df (z) (hz : z ∈ B) : HasFDerivAt g _ z := hasFDerivAt_smoothMin_neg_comp hε.ne' (du z hz) (dv z hz)
  have slopeTop (z) (hz : z ∈ segment ℝ x y) :
      ‖-fderiv ℝ (F.signedNormalHeight ν tube) z‖ ≤ 1 := by
    rw [norm_neg]; exact ((pt z (seg hz)).2.1).le
  have slopeWall (z) (hz : z ∈ segment ℝ x y) :
      ‖a⁻¹ • -fderiv ℝ (trenchFunction F ν tube rim a) z‖ ≤ 3 := by
    have atx : ‖fderiv ℝ (trenchFunction F ν tube rim a) x‖ ≤ 5*a/2 := by
      linarith [(pt x xm).2.2.2]
    have step := LQ z (seg hz) x xm
    have len := norm_sub_le_of_mem_segment hz
    have tri := norm_le_insert' (fderiv ℝ (trenchFunction F ν tube rim a) z)
      (fderiv ℝ (trenchFunction F ν tube rim a) x)
    rw [norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg ha.le,inv_mul_le_iff₀ ha]
    linarith
  intro z hz
  have len := norm_sub_le_of_mem_segment hz
  refine ⟨(df z (seg hz)).differentiableAt,?_,?_⟩
  · rw [(df z (seg hz)).fderiv]
    set θ := smoothMaxWeight (c*a) (seamTop F ν tube a z) (-seamWall F ν tube rim a z)
    have θ0 : 0 ≤ θ := smoothMaxWeight_nonneg _ _ _
    have θ1 : θ ≤ 1 := smoothMaxWeight_le_one _ _ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg θ0,Real.norm_of_nonneg (sub_nonneg.mpr θ1)]
    nlinarith [mul_le_mul_of_nonneg_left (slopeTop z hz) θ0,
      mul_le_mul_of_nonneg_left (slopeWall z hz) (sub_nonneg.mpr θ1)]
  · have topStep : |(-seamTop F ν tube a z) - (-seamTop F ν tube a x)| ≤ 1 * ‖z-x‖ := by
      rw [← Real.norm_eq_abs]
      exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (f := fun y => -seamTop F ν tube a y)
        (fun w hw => (nu w (seg hw)).differentiableAt)
        (fun w hw => by rw [(nu w (seg hw)).fderiv]; exact slopeTop w hw)
        (left_mem_segment ℝ x y) hz
    have wallStep : |seamWall F ν tube rim a z - seamWall F ν tube rim a x| ≤ 3 * ‖z-x‖ := by
      rw [← Real.norm_eq_abs]
      exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (dv w (seg hw)).differentiableAt)
        (fun w hw => by rw [(dv w (seg hw)).fderiv]; exact slopeWall w hw)
        (left_mem_segment ℝ x y) hz
    have topLip : ‖-fderiv ℝ (F.signedNormalHeight ν tube) z -
        -fderiv ℝ (F.signedNormalHeight ν tube) x‖ ≤ 3/a * ‖z-x‖ := by
      rw [neg_sub_neg,norm_sub_rev]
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
    have key := norm_smoothMin_fderiv_sub_le hε (nu x xm) (dv x xm) (nu z (seg hz)) (dv z (seg hz))
      topStep wallStep (slopeTop z hz) (slopeWall z hz) topLip wallLip
    have e : (4/(c*a)*(1+3)^2 + 3/a) = 64/(c*a)+3/a := by ring
    rw [e] at key
    exact key

/-! ### The normal collar of the patch -/

/-- Normal lines from distinct points of the reentrant patch have no collision
at depth less than `c·a/400` on either side. The patch contains the fillet
together with the entire flank below it and the top face inside the trench. -/
theorem reentrant_trench_tube_injective {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/64) :
    let g := reentrantTrench F ν tube rim a c
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal g v.1)
      (reentrantTrenchPatch F ν tube rim a c ×ˢ Ioo (-(c*a/400)) (c*a/400)) := by
  intro g
  have hε : 0 < c*a := mul_pos hc0 ha
  apply normalOffset_injOn_of_fderiv_segment_bound (m := 1/3) (K := 64/(c*a)+3/a)
    (by norm_num) (by positivity)
  · have e : 2*(c*a/400)*((64/(c*a)+3/a)/(1/3)) = (384+18*c)/400 := by field_simp; ring
    rw [e,div_lt_one (by norm_num)]
    linarith
  · exact fun x hx => hx.1
  · exact fun x hx => reentrant_trench_gradient F ν tube hc hne hsub reach curv ha hs hc0 hc1 hx
  · intro x hx y hy short z hz
    have chordLen : ‖y-x‖ ≤ a/16 := by
      rw [← dist_eq_norm,dist_comm]
      nlinarith
    obtain ⟨dz,-,lip⟩ := reentrantTrench_fderiv_segment_bound F ν tube hc hne hsub reach curv
      ha hs hc0 hx.2 chordLen z hz
    exact ⟨dz,lip.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz)
      (by positivity))⟩

/-- The same collar on the part of the patch near the top face. -/
theorem reentrant_seam_tube_injective {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/64) (c₁ : ℝ) :
    let g := reentrantTrench F ν tube rim a c
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal g v.1)
      (reentrantSeamPatch F ν tube rim a c c₁ ×ˢ Ioo (-(c*a/400)) (c*a/400)) :=
  (reentrant_trench_tube_injective F ν tube hc hne hsub reach curv ha hs hc0 hc1).mono
    (prod_mono (reentrantSeamPatch_subset F ν tube rim a c c₁) subset_rfl)

/-- The collar is two-sided: at depth less than `c·a/400` the reentrant
function is positive on the offsets along the normal and negative on the
offsets against it. The material is on the negative side. -/
theorem reentrant_trench_collar_sign {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/64) {x : Ambient d}
    (hx : x ∈ reentrantTrenchPatch F ν tube rim a c) {t : ℝ} (ht : |t| < c*a/400) :
    let g := reentrantTrench F ν tube rim a c
    (0 < t → 0 < g (x + t • SmoothLevel.normal g x)) ∧
      (t < 0 → g (x + t • SmoothLevel.normal g x) < 0) := by
  intro g
  have hε : 0 < c*a := mul_pos hc0 ha
  have grad := reentrant_trench_gradient F ν tube hc hne hsub reach curv ha hs hc0 hc1 hx
  have unit := SmoothLevel.norm_normal g (lt_of_lt_of_le (by norm_num) grad)
  have key (ht0 : t ≠ 0) : 0 < t * g (x + t • SmoothLevel.normal g x) := by
    apply normalOffset_sign (m := 1/3) (K := 64/(c*a)+3/a) (by norm_num) grad hx.1 ht0
    · have e : c*a/400*(64/(c*a)+3/a) = (64+3*c)/400 := by field_simp
      have := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ 64/(c*a)+3/a by positivity)
      rw [e] at this
      linarith
    · intro z hz
      have len : ‖x + t • SmoothLevel.normal g x - x‖ = |t| := by
        rw [add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_eq_abs]
      obtain ⟨dz,-,lip⟩ := reentrantTrench_fderiv_segment_bound F ν tube hc hne hsub reach curv
        ha hs hc0 hx.2 (y := x + t • SmoothLevel.normal g x) (by rw [len]; nlinarith) z hz
      refine ⟨dz,lip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      rw [← len]
      exact norm_sub_le_of_mem_segment hz
  constructor
  · intro pos
    exact (pos_iff_pos_of_mul_pos (key pos.ne')).mp pos
  · intro neg
    exact (neg_iff_neg_of_mul_pos (key neg.ne)).mp neg

/-! ### The patch is the boundary of the rounded material near the rim -/

/-- Within `3a/4` of the rim, the frontier of the rounded reentrant material
is exactly the patch. -/
theorem frontier_reentrantTrench_inter {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a c : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/64) :
    frontier {x | reentrantTrench F ν tube rim a c x ≤ 0} ∩ {x | infDist x rim < 3*a/4} =
      reentrantTrenchPatch F ν tube rim a c := by
  set g := reentrantTrench F ν tube rim a c with hg
  have hε : 0 < c*a := mul_pos hc0 ha
  ext x
  constructor
  · rintro ⟨edge,close⟩
    have cont : ContinuousAt g x :=
      (reentrantTrench_fderiv_segment_bound F ν tube hc hne hsub reach curv ha hs hc0 close
        (y := x) (by rw [sub_self,norm_zero]; positivity) x (left_mem_segment ℝ x x)).1.continuousAt
    refine ⟨?_,close⟩
    rcases lt_trichotomy (g x) 0 with neg | zero | pos
    · have inside : x ∈ interior {x | g x ≤ 0} :=
        mem_interior_iff_mem_nhds.mpr
          ((cont.eventually (gt_mem_nhds neg)).mono fun y hy => le_of_lt hy)
      exact absurd inside edge.2
    · exact zero
    · have outside : x ∉ closure {x | g x ≤ 0} := by
        intro mem
        obtain ⟨y,hy,le⟩ := (mem_closure_iff_nhds.mp mem) _ (cont.eventually (lt_mem_nhds pos))
        exact absurd (show g y ≤ 0 from le) (not_le.mpr (show 0 < g y from hy))
      exact absurd edge.1 outside
  · intro hx
    refine ⟨⟨subset_closure (show g x ≤ 0 from hx.1.le),?_⟩,hx.2⟩
    intro inside
    obtain ⟨δ,δpos,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
    have grad := reentrant_trench_gradient F ν tube hc hne hsub reach curv ha hs hc0 hc1 hx
    have unit := SmoothLevel.norm_normal g (lt_of_lt_of_le (by norm_num) grad)
    let t := min (δ/2) (c*a/800)
    have tpos : 0 < t := lt_min (by positivity) (by positivity)
    have tsmall : |t| < c*a/400 := by
      rw [abs_of_pos tpos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have sign := (reentrant_trench_collar_sign F ν tube hc hne hsub reach curv ha hs hc0 hc1
      hx tsmall).1 tpos
    have mem : x + t • SmoothLevel.normal g x ∈ ball x δ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_eq_abs,
        abs_of_pos tpos]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact absurd (show g _ ≤ 0 from hball mem) (not_le.mpr sign)

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrench_mixed_bounds,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hasFDerivAt_reentrantTrench,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_trench_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mem_trenchFlank_of_near,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrenchPatch_flank_branch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.trenchFlank_subset_reentrantTrenchPatch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.top_subset_reentrantTrenchPatch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrenchPatch_top_branch,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mem_reentrantSeamPatch_of_mixed,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrantTrench_fderiv_segment_bound,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_trench_tube_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_seam_tube_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reentrant_trench_collar_sign,
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_reentrantTrench_inter] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
