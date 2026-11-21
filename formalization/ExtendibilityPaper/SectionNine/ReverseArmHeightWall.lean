import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric
import ExtendibilityPaper.SectionNine.ReverseUniformCompletedArmCap

/-! # The height wall of the actual replacement lens

The replacement disk of Theorem 9.13 is the rounded lens over the smoothed
base, and its marked equator is the graph of the mean `mid` of the two
smoothed sheet heights over the base boundary. The height wall is the
vertical displacement from the graph of `mid`,
`heightWall x = height(x) - mid(base(x))`, a function on the whole ambient
space. It is `C∞`, its derivative in the vertical direction is one, it is
`10/7`-Lipschitz, and its derivative is Lipschitz with the constant `M_d/ρ`
of the mollified heights. On the boundary sphere its sign is the sign of
the source latitude, so the two marked patches and the equator are the
parts of the boundary where it is nonnegative, nonpositive and zero. In
the coordinates of the lens it increases along every vertical fibre at
rate at least one, so each of its superlevels is the region above a graph
over the base.

The levels of the height wall are vertical translates of the graph of
`mid`. They are tilted against the normals of the vertical side by the
slope of `mid`, which is bounded only by one. The hole cut from the slab of
thickness `a` by the level `-w` therefore lies between the metric holes of
wall radii `7w/10` and `w + 17a/7`, and these two radii never both meet
the window `[a + δ, 2a)` required of an admissible hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
open Set Function Metric Topology Filter
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmHeightWall
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseCompletedArm
  ReverseUniformCompletedArm

/-- The projection of the product ambient space to the base. -/
def baseL (d : ℕ) : WithLp 2 (Ambient d × ℝ) →L[ℝ] Ambient d :=
  (ContinuousLinearMap.fst ℝ (Ambient d) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ : _ →L[ℝ] Ambient d × ℝ)

/-- The height coordinate of the product ambient space. -/
def heightL (d : ℕ) : WithLp 2 (Ambient d × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Ambient d) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ : _ →L[ℝ] Ambient d × ℝ)

theorem baseL_apply (d : ℕ) (P : WithLp 2 (Ambient d × ℝ)) : baseL d P = P.fst := rfl

theorem heightL_apply (d : ℕ) (P : WithLp 2 (Ambient d × ℝ)) : heightL d P = P.snd := rfl

theorem norm_fst_le (d : ℕ) (P : WithLp 2 (Ambient d × ℝ)) : ‖P.fst‖ ≤ ‖P‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 P
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by rw [hsq]; nlinarith [sq_nonneg ‖P.snd‖])

theorem norm_baseL_le (d : ℕ) : ‖baseL d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun P => by
    rw [one_mul]
    exact norm_fst_le d P

/-- The height wall in the Euclidean ambient space of the replacement disk. -/
def heightWall (d : ℕ) (ρ : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
    (x : Ambient (d+1)) : ℝ :=
  wall ρ f g hf hg ((ambientEquiv d).symm x)

/-- The unit vertical direction of the Euclidean ambient space. -/
def vertical (d : ℕ) : Ambient (d+1) := ambientEquiv d (WithLp.toLp 2 ((0:Ambient d),(1:ℝ)))

section Wall
variable {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "wl" => wall ρ f g hf hg
local notation "mid" => smoothedEquatorHeight d ρ f g hf hg

theorem wall_eq (P : W) : wl P = P.snd - mid P.fst := by
  unfold wall smoothedEquatorHeight
  rw [smul_eq_mul]
  ring

theorem wall_fun_eq : wl = fun P : W => heightL d P - mid (baseL d P) :=
  funext fun P => wall_eq f g hf hg P

include hρ in
theorem wall_contDiff : ContDiff ℝ ∞ wl := by
  rw [wall_fun_eq]
  exact (heightL d).contDiff.sub
    ((smoothedEquatorHeight_spec d hρ f g hf hg).1.comp (baseL d).contDiff)

/-- A vertical displacement changes the height wall by its length. -/
theorem wall_add_vertical (P : W) (s : ℝ) :
    wl (P + WithLp.toLp 2 ((0:Ambient d),s)) = wl P + s := by
  have h1 : (P + WithLp.toLp 2 ((0:Ambient d),s)).fst = P.fst := by
    change P.fst + 0 = P.fst
    rw [add_zero]
  have h2 : (P + WithLp.toLp 2 ((0:Ambient d),s)).snd = P.snd + s := rfl
  rw [wall_eq, wall_eq, h1, h2]
  ring

include hρ in
/-- The tilt of the height wall. Its change is at most the change of the
height plus the horizontal displacement. -/
theorem wall_sub_le (P Q : W) : |wl P - wl Q| ≤ |P.snd - Q.snd| + dist P.fst Q.fst := by
  have hm := ((smoothedEquatorHeight_spec d hρ f g hf hg).2.1).dist_le_mul P.fst Q.fst
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hm
  rw [wall_eq, wall_eq, show P.snd - mid P.fst - (Q.snd - mid Q.fst) =
    (P.snd - Q.snd) - (mid P.fst - mid Q.fst) by ring]
  have h := abs_sub (P.snd - Q.snd) (mid P.fst - mid Q.fst)
  linarith

include hρ in
theorem wall_lipschitz : LipschitzWith (10/7) wl := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  have h := wall_dist hρ f g hf hg P Q
  have hc : ((10/7 : ℝ≥0) : ℝ) = 10/7 := by norm_num
  rw [Real.dist_eq, hc]
  linarith

include hρ in
theorem wall_hasFDerivAt (P : W) :
    HasFDerivAt wl (heightL d - (fderiv ℝ mid P.fst).comp (baseL d)) P := by
  rw [wall_fun_eq]
  have hmid := ((smoothedEquatorHeight_spec d hρ f g hf hg).1.differentiable (by simp)
    P.fst).hasFDerivAt
  exact (heightL d).hasFDerivAt.sub (hmid.comp P (baseL d).hasFDerivAt)

include hρ in
theorem wall_fderiv (P : W) :
    fderiv ℝ wl P = heightL d - (fderiv ℝ mid P.fst).comp (baseL d) :=
  (wall_hasFDerivAt hρ f g hf hg P).fderiv

include hρ in
/-- The derivative of the height wall in the vertical direction is one. -/
theorem wall_fderiv_vertical (P : W) :
    fderiv ℝ wl P (WithLp.toLp 2 ((0:Ambient d),(1:ℝ))) = 1 := by
  rw [wall_fderiv hρ]
  change (1:ℝ) - fderiv ℝ mid P.fst (0:Ambient d) = 1
  rw [map_zero, sub_zero]

include hρ in
/-- The derivative of the height wall is Lipschitz with the constant of the
mollified heights. -/
theorem wall_fderiv_lipschitz :
    LipschitzWith (mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩) (fderiv ℝ wl) := by
  have hM := (smoothedEquatorHeight_spec d hρ f g hf hg).2.2
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [wall_fderiv hρ, wall_fderiv hρ, dist_eq_norm,
    show heightL d - (fderiv ℝ mid P.fst).comp (baseL d) -
      (heightL d - (fderiv ℝ mid Q.fst).comp (baseL d)) =
      -((fderiv ℝ mid P.fst - fderiv ℝ mid Q.fst).comp (baseL d)) by
        rw [ContinuousLinearMap.sub_comp]; abel, norm_neg]
  have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ mid P.fst - fderiv ℝ mid Q.fst)
    (baseL d)
  have h2 := hM.dist_le_mul P.fst Q.fst
  rw [dist_eq_norm] at h2
  have h3 : dist P.fst Q.fst ≤ dist P Q := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fst_le d (P - Q)
  have hK : (0:ℝ) ≤ ((mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩ : ℝ≥0) : ℝ) :=
    NNReal.coe_nonneg _
  calc ‖(fderiv ℝ mid P.fst - fderiv ℝ mid Q.fst).comp (baseL d)‖
      ≤ ‖fderiv ℝ mid P.fst - fderiv ℝ mid Q.fst‖ * ‖baseL d‖ := h1
    _ ≤ ‖fderiv ℝ mid P.fst - fderiv ℝ mid Q.fst‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_baseL_le d) (norm_nonneg _)
    _ ≤ _ := by
        rw [mul_one]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hK)

end Wall

section Lens
variable {d : ℕ} {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "Λ" => smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder
local notation "wl" => wall ρ f g hf hg

/-- The height wall along the vertical fibre of the lens over `z`. -/
def fibreWall (ρ b : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
    (z : Ambient d) (s : ℝ) : ℝ :=
  s + (smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f z) -
    smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f z))/2 * verticalStretchSign b s

theorem wall_lens_eq_fibreWall (q : W) :
    wl (Λ q) = fibreWall ρ b f g hf hg q.fst q.snd :=
  wall_lens hρ hb f g hf hg hfg horder q

include hb hfg horder in
/-- Along a vertical fibre of the lens the height wall increases at rate at
least one. -/
theorem fibreWall_sub_ge (z : Ambient d) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    s₂ - s₁ ≤ fibreWall ρ b f g hf hg z s₂ - fibreWall ρ b f g hf hg z s₁ := by
  have hG := halfGap_nonneg f g hf hg hfg horder (ρ := ρ) (smoothedSheetBase d ρ f z)
  have hσ := mul_le_mul_of_nonneg_left (verticalStretchSign_monotone hb h) hG
  unfold fibreWall
  linarith

include hb hfg horder in
theorem fibreWall_strictMono (z : Ambient d) : StrictMono (fibreWall ρ b f g hf hg z) := by
  intro s₁ s₂ h
  have := fibreWall_sub_ge (ρ := ρ) hb f g hf hg hfg horder z h.le
  linarith

theorem fibreWall_continuous (z : Ambient d) : Continuous (fibreWall ρ b f g hf hg z) := by
  unfold fibreWall
  exact continuous_id.add (continuous_const.mul (verticalStretchSign_contDiff b).continuous)

include hb hfg horder in
theorem fibreWall_surjective (z : Ambient d) : Surjective (fibreWall ρ b f g hf hg z) := by
  have hG := halfGap_nonneg f g hf hg hfg horder (ρ := ρ) (smoothedSheetBase d ρ f z)
  set G := (up (smoothedSheetBase d ρ f z) - lo (smoothedSheetBase d ρ f z))/2 with hGdef
  apply (fibreWall_continuous f g hf hg z).surjective
  · refine tendsto_atTop_mono (fun s => ?_) (tendsto_atTop_add_const_right _ (-G) tendsto_id)
    have h := mul_le_mul_of_nonneg_left (verticalStretchSign_bounds b s).1 hG
    change s + -G ≤ s + G * verticalStretchSign b s
    linarith
  · refine tendsto_atBot_mono (fun s => ?_) (tendsto_atBot_add_const_right _ G tendsto_id)
    have h := mul_le_mul_of_nonneg_left (verticalStretchSign_bounds b s).2 hG
    change s + G * verticalStretchSign b s ≤ s + G
    linarith

include hfg horder in
/-- Every superlevel of the height wall is, in the coordinates of the lens,
the region above a graph over the base. -/
theorem exists_wall_cut (w : ℝ) :
    ∃ γ : Ambient d → ℝ, (∀ z, fibreWall ρ b f g hf hg z (γ z) = w) ∧
      ∀ q : W, w ≤ wl (Λ q) ↔ γ q.fst ≤ q.snd := by
  choose γ hγ using fun z => fibreWall_surjective hb f g hf hg hfg horder z w
  refine ⟨γ,hγ,fun q => ?_⟩
  rw [wall_lens_eq_fibreWall hρ hb f g hf hg hfg horder, ← hγ q.fst]
  exact (fibreWall_strictMono hb f g hf hg hfg horder q.fst).le_iff_le

theorem wall_lens_nonneg_iff (q : W) : 0 ≤ wl (Λ q) ↔ 0 ≤ q.snd := by
  constructor
  · intro h
    by_contra hcon
    have h1 := wall_lens_le hρ hb f g hf hg hfg horder q (not_le.mp hcon).le
    linarith [not_le.mp hcon]
  · intro h
    exact h.trans (wall_lens_ge hρ hb f g hf hg hfg horder q h)

theorem wall_lens_nonpos_iff (q : W) : wl (Λ q) ≤ 0 ↔ q.snd ≤ 0 := by
  constructor
  · intro h
    by_contra hcon
    have h1 := wall_lens_ge hρ hb f g hf hg hfg horder q (not_le.mp hcon).le
    linarith [not_le.mp hcon]
  · intro h
    exact (wall_lens_le hρ hb f g hf hg hfg horder q h).trans h

theorem wall_lens_eq_zero_iff (q : W) : wl (Λ q) = 0 ↔ q.snd = 0 := by
  constructor
  · intro h
    exact le_antisymm ((wall_lens_nonpos_iff hρ hb f g hf hg hfg horder q).mp h.le)
      ((wall_lens_nonneg_iff hρ hb f g hf hg hfg horder q).mp h.ge)
  · intro h
    exact le_antisymm ((wall_lens_nonpos_iff hρ hb f g hf hg hfg horder q).mpr h.le)
      ((wall_lens_nonneg_iff hρ hb f g hf hg hfg horder q).mpr h.ge)

/-- The lens moves a point from the equatorial point of its fibre by the
absolute value of its height wall. -/
theorem lens_vertical_dist (q : W) :
    dist (Λ q) (Λ (WithLp.toLp 2 (q.fst,0))) = |wl (Λ q)| := by
  set z := smoothedSheetBase d ρ f q.fst with hz
  set G := (up z - lo z)/2 with hG
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (Λ q - Λ (WithLp.toLp 2 (q.fst,0)))
  have hfst : (Λ q - Λ (WithLp.toLp 2 (q.fst,0))).fst = 0 := by
    change z - z = 0
    exact sub_self z
  have hsnd : (Λ q - Λ (WithLp.toLp 2 (q.fst,0))).snd =
      q.snd + G * verticalStretchSign b q.snd := by
    change ((lo z + up z)/2 + q.snd + G * verticalStretchSign b q.snd) -
      ((lo z + up z)/2 + 0 + G * verticalStretchSign b 0) = _
    rw [verticalStretchSign_zero]
    ring
  rw [hfst, hsnd, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add, Real.norm_eq_abs,
    sq_abs, ← dist_eq_norm] at hsq
  rw [wall_lens hρ hb f g hf hg hfg horder q]
  change _ = |q.snd + G * verticalStretchSign b q.snd|
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), sq_abs]
  exact hsq

end Lens

section Ambient
variable (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "wl" => wall ρ f g hf hg
local notation "hw" => heightWall d ρ f g hf hg
local notation "A" => ((ambientEquiv d).symm.toContinuousLinearEquiv : Ambient (d+1) →L[ℝ] W)

theorem heightWall_fun_eq : hw = wl ∘ A := rfl

theorem norm_vertical : ‖vertical d‖ = 1 := by
  unfold vertical
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_snd, norm_one]

include hρ in
theorem heightWall_contDiff : ContDiff ℝ ∞ hw :=
  (wall_contDiff hρ f g hf hg).comp (ambientEquiv d).symm.toContinuousLinearEquiv.contDiff

include hρ in
/-- The height wall is `10/7`-Lipschitz. -/
theorem heightWall_lipschitz : LipschitzWith (10/7) hw := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (wall_lipschitz hρ f g hf hg).dist_le_mul ((ambientEquiv d).symm x)
    ((ambientEquiv d).symm y)
  rwa [(ambientEquiv d).symm.dist_map] at h

include hρ in
theorem heightWall_fderiv (x : Ambient (d+1)) :
    fderiv ℝ hw x = (fderiv ℝ wl ((ambientEquiv d).symm x)).comp A := by
  rw [heightWall_fun_eq]
  exact (((wall_contDiff hρ f g hf hg).differentiable (by simp)
    ((ambientEquiv d).symm x)).hasFDerivAt.comp x (A).hasFDerivAt).fderiv

include hρ in
/-- The derivative of the height wall in the vertical direction is one. -/
theorem heightWall_fderiv_vertical (x : Ambient (d+1)) : fderiv ℝ hw x (vertical d) = 1 := by
  rw [heightWall_fderiv d hρ]
  change fderiv ℝ wl ((ambientEquiv d).symm x)
    ((ambientEquiv d).symm (ambientEquiv d (WithLp.toLp 2 ((0:Ambient d),(1:ℝ))))) = 1
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact wall_fderiv_vertical hρ f g hf hg _

include hρ in
/-- The gradient of the height wall has norm at least one everywhere. -/
theorem one_le_norm_fderiv_heightWall (x : Ambient (d+1)) : 1 ≤ ‖fderiv ℝ hw x‖ := by
  have h := (fderiv ℝ hw x).le_opNorm (vertical d)
  rw [heightWall_fderiv_vertical d hρ, norm_vertical, mul_one, norm_one] at h
  exact h

include hρ in
/-- The derivative of the height wall is Lipschitz with the constant
`M_d/ρ` of the mollified heights. -/
theorem heightWall_fderiv_lipschitz :
    LipschitzWith (mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩) (fderiv ℝ hw) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [heightWall_fderiv d hρ, heightWall_fderiv d hρ, dist_eq_norm,
    ← ContinuousLinearMap.sub_comp]
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (fderiv ℝ wl ((ambientEquiv d).symm x) - fderiv ℝ wl ((ambientEquiv d).symm y)) A
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact ((ambientEquiv d).symm.norm_map v).le
  have h2 := (wall_fderiv_lipschitz hρ f g hf hg).dist_le_mul ((ambientEquiv d).symm x)
    ((ambientEquiv d).symm y)
  rw [(ambientEquiv d).symm.dist_map, dist_eq_norm] at h2
  calc _ ≤ ‖fderiv ℝ wl ((ambientEquiv d).symm x) - fderiv ℝ wl ((ambientEquiv d).symm y)‖ *
        ‖A‖ := h1
    _ ≤ ‖fderiv ℝ wl ((ambientEquiv d).symm x) - fderiv ℝ wl ((ambientEquiv d).symm y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h2

/-- A vertical displacement changes the height wall by its length. -/
theorem heightWall_add_vertical (x : Ambient (d+1)) (s : ℝ) :
    hw (x + s • vertical d) = hw x + s := by
  unfold heightWall vertical
  rw [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have he : s • WithLp.toLp 2 ((0:Ambient d),(1:ℝ)) = WithLp.toLp 2 ((0:Ambient d),s) := by
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [he]
  exact wall_add_vertical f g hf hg _ s

end Ambient

section Disk
variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "F₀" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "Λ" =>
  smoothedRoundedLensAmbientDiffeomorph hρ (by linarith : 0 < b) f g hf hg hfg horder
local notation "Dc" => standardRoundedCylinderDiffeomorph (E := Ambient d) hη hηsmall hb
local notation "wl" => wall ρ f g hf hg
local notation "hw" => heightWall d ρ f g hf hg
local notation "j" => Fin.last d

theorem heightWall_boundaryMap (x : Boundary (d+1)) :
    hw ((F₀).boundaryMap x) = wl (Λ (Dc (CanonicalAmbientSplit.split d x.val))) := by
  rw [diskEmbedding_boundaryMap]
  unfold heightWall
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- On the boundary sphere the height wall has the sign of the source
latitude. -/
theorem heightWall_boundary_nonneg_iff (x : Boundary (d+1)) :
    0 ≤ hw ((F₀).boundaryMap x) ↔ 0 ≤ x.val j := by
  rw [heightWall_boundaryMap, wall_lens_nonneg_iff,
    standardRoundedCylinderDiffeomorph_snd_nonneg_iff, CanonicalAmbientSplit.split_snd]

theorem heightWall_boundary_nonpos_iff (x : Boundary (d+1)) :
    hw ((F₀).boundaryMap x) ≤ 0 ↔ x.val j ≤ 0 := by
  rw [heightWall_boundaryMap, wall_lens_nonpos_iff,
    standardRoundedCylinderDiffeomorph_snd_nonpos_iff, CanonicalAmbientSplit.split_snd]

theorem heightWall_boundary_eq_zero_iff (x : Boundary (d+1)) :
    hw ((F₀).boundaryMap x) = 0 ↔ x.val j = 0 := by
  constructor
  · intro h
    exact le_antisymm
      ((heightWall_boundary_nonpos_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mp h.le)
      ((heightWall_boundary_nonneg_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mp h.ge)
  · intro h
    exact le_antisymm
      ((heightWall_boundary_nonpos_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mpr h.le)
      ((heightWall_boundary_nonneg_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mpr h.ge)

/-- The upper patch is the part of the boundary where the height wall is
nonnegative. -/
theorem upperPatch_eq_heightWall :
    (F₀).upperPatch j = range (F₀).boundaryMap ∩ {x | 0 ≤ hw x} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_range_self x,
      (heightWall_boundary_nonneg_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mpr hx⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,
      (heightWall_boundary_nonneg_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mp h,rfl⟩

/-- The lower patch is the part of the boundary where the height wall is
nonpositive. -/
theorem lowerPatch_eq_heightWall :
    (F₀).lowerPatch j = range (F₀).boundaryMap ∩ {x | hw x ≤ 0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_range_self x,
      (heightWall_boundary_nonpos_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mpr hx⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,
      (heightWall_boundary_nonpos_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mp h,rfl⟩

/-- The marked equator is the zero set of the height wall on the boundary. -/
theorem equator_eq_heightWall :
    (F₀).equator j = range (F₀).boundaryMap ∩ {x | hw x = 0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_range_self x,
      (heightWall_boundary_eq_zero_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mpr hx⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,
      (heightWall_boundary_eq_zero_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x).mp h,rfl⟩

/-- The height wall is bounded below by `-10/7` of the distance to the
upper patch. -/
theorem neg_infDist_upper_le_heightWall (x : Ambient (d+1)) :
    -(10/7 * infDist x ((F₀).upperPatch j)) ≤ hw x := by
  obtain ⟨y,hy,hxy⟩ := ((F₀).isCompact_upperPatch j).exists_infDist_eq_dist
    (upperPatch_nonempty (F₀) j) x
  rw [upperPatch_eq_heightWall] at hy
  have hy0 : 0 ≤ hw y := hy.2
  have h := (heightWall_lipschitz d hρ f g hf hg).dist_le_mul x y
  have hc : ((10/7 : ℝ≥0) : ℝ) = 10/7 := by norm_num
  rw [Real.dist_eq, hc, ← hxy] at h
  linarith [(abs_le.mp h).1]

/-- The height wall is bounded above by `10/7` of the distance to the
lower patch. -/
theorem heightWall_le_infDist_lower (x : Ambient (d+1)) :
    hw x ≤ 10/7 * infDist x ((F₀).lowerPatch j) := by
  obtain ⟨y,hy,hxy⟩ := ((F₀).isCompact_lowerPatch j).exists_infDist_eq_dist
    (lowerPatch_nonempty (F₀) j) x
  rw [lowerPatch_eq_heightWall] at hy
  have hy0 : hw y ≤ 0 := hy.2
  have h := (heightWall_lipschitz d hρ f g hf hg).dist_le_mul x y
  have hc : ((10/7 : ℝ≥0) : ℝ) = 10/7 := by norm_num
  rw [Real.dist_eq, hc, ← hxy] at h
  linarith [(abs_le.mp h).2]

/-- A boundary point whose height wall has absolute value at most
`b - 2η` lies on the vertical side, and its distance to the equator point
of its fibre, which lies in both patches, is that absolute value. -/
theorem exists_equator_point_of_small_heightWall (p : Boundary (d+1))
    (hside : |hw ((F₀).boundaryMap p)| ≤ b - 2*η) :
    ∃ y ∈ (F₀).equator j, dist ((F₀).boundaryMap p) y = |hw ((F₀).boundaryMap p)| := by
  have hb0 : 0 < b := by linarith
  set q := Dc (CanonicalAmbientSplit.split d p.val) with hq
  have hp1 : ‖CanonicalAmbientSplit.split d p.val‖ = 1 := by
    rw [CanonicalAmbientSplit.norm_split]
    exact mem_sphere_zero_iff_norm.mp p.property
  have hwq : hw ((F₀).boundaryMap p) = wl (Λ q) :=
    heightWall_boundaryMap d ρ hρ f g hf hg η b hfg horder hη hηsmall hb p
  have hsnd : |q.snd| ≤ |wl (Λ q)| := by
    rcases le_total 0 q.snd with h | h
    · have h1 := wall_lens_ge hρ hb0 f g hf hg hfg horder q h
      rw [abs_of_nonneg h, abs_of_nonneg (h.trans h1)]
      exact h1
    · have h1 := wall_lens_le hρ hb0 f g hf hg hfg horder q h
      rw [abs_of_nonpos h, abs_of_nonpos (h1.trans h)]
      linarith
  have hq1 : ‖q.fst‖ = 1 :=
    cylinder_level_side hη (cylinder_level hη hηsmall hb hp1) (by rw [← hwq] at hsnd; linarith)
  let p₀ : W := WithLp.toLp 2 (q.fst,0)
  have hp₀ : ‖p₀‖ = 1 := by
    change ‖WithLp.toLp 2 (q.fst,(0:ℝ))‖ = 1
    rw [WithLp.norm_toLp_fst]
    exact hq1
  have hfix : Dc p₀ = p₀ :=
    standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb ⟨hq1,rfl⟩
  let x₀ : Boundary (d+1) := ⟨(CanonicalAmbientSplit.split d).symm p₀,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hp₀)⟩
  refine ⟨(F₀).boundaryMap x₀,⟨x₀,?_,rfl⟩,?_⟩
  · change ((CanonicalAmbientSplit.split d).symm p₀) j = 0
    rw [CanonicalAmbientSplit.split_symm_last]
    rfl
  · rw [diskEmbedding_boundary_dist, hwq]
    change dist (Λ q) (Λ (Dc (CanonicalAmbientSplit.split d
      ((CanonicalAmbientSplit.split d).symm p₀)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hfix]
    exact lens_vertical_dist hρ hb0 f g hf hg hfg horder q

/-- A point of the closed slab of thickness `a` whose height wall is at
least `-w` is within `a + (w + 10a/7)` of the upper patch. -/
theorem infDist_upper_le_of_heightWall {a w : ℝ} (ha : 0 ≤ a) (hw0 : 0 ≤ w)
    (hside : w + 10/7*a ≤ b - 2*η) {x : Ambient (d+1)}
    (hx : x ∈ cthickening a (range (F₀).boundaryMap)) (hxw : -w ≤ hw x) :
    infDist x ((F₀).upperPatch j) ≤ a + (w + 10/7*a) := by
  have hne : (range (F₀).boundaryMap).Nonempty :=
    (upperPatch_nonempty (F₀) j).mono (image_subset_range _ _)
  obtain ⟨y,⟨p,rfl⟩,hxy⟩ :=
    (isCompact_range (F₀).boundaryMap.contMDiff.continuous).exists_infDist_eq_dist hne x
  have hda : dist x ((F₀).boundaryMap p) ≤ a := by
    rw [← hxy]
    exact infDist_le_of_mem_cthickening (F₀) ha hx
  have hlip := (heightWall_lipschitz d hρ f g hf hg).dist_le_mul x ((F₀).boundaryMap p)
  have hc : ((10/7 : ℝ≥0) : ℝ) = 10/7 := by norm_num
  rw [Real.dist_eq, hc] at hlip
  have hlow : -(w + 10/7*a) ≤ hw ((F₀).boundaryMap p) := by
    linarith [(abs_le.mp hlip).2]
  by_cases hpos : 0 ≤ hw ((F₀).boundaryMap p)
  · have hmem : (F₀).boundaryMap p ∈ (F₀).upperPatch j := by
      rw [upperPatch_eq_heightWall]
      exact ⟨mem_range_self p,hpos⟩
    exact (infDist_le_dist_of_mem hmem).trans (by linarith)
  · have hneg : hw ((F₀).boundaryMap p) < 0 := not_le.mp hpos
    have habs : |hw ((F₀).boundaryMap p)| ≤ w + 10/7*a := by
      rw [abs_of_neg hneg]
      linarith
    obtain ⟨y,hy,hd⟩ := exists_equator_point_of_small_heightWall d ρ hρ f g hf hg η b hfg horder
      hη hηsmall hb p (habs.trans hside)
    have h1 := infDist_le_dist_of_mem (x := x) ((F₀).equator_subset_upperPatch j hy)
    have h2 := dist_triangle x ((F₀).boundaryMap p) y
    linarith

/-- The hole cut from the closed slab by the level `-w` of the height wall
lies between the metric holes of wall radii `7w/10` and `a + (w + 10a/7)`. -/
theorem heightHole_sandwich {a w : ℝ} (ha : 0 ≤ a) (hw0 : 0 ≤ w)
    (hside : w + 10/7*a ≤ b - 2*η) :
    MetricSandwich (F₀) (EuclideanSpace.single j (1:ℝ) : Ambient (d+1)) a (7/10*w)
      (a + (w + 10/7*a)) (cthickening a (range (F₀).boundaryMap) ∩ {x | -w ≤ hw x}) := by
  constructor
  · rintro x ⟨hxa,hxc⟩
    refine ⟨hxa,?_⟩
    have hxc' : infDist x (nearPatch (F₀) (EuclideanSpace.single j (1:ℝ))) ≤ 7/10*w := hxc
    rw [nearPatch_pole] at hxc'
    have h := neg_infDist_upper_le_heightWall d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x
    change -w ≤ hw x
    linarith
  · rintro x ⟨hxa,hxw⟩
    refine ⟨hxa,?_⟩
    change infDist x (nearPatch (F₀) (EuclideanSpace.single j (1:ℝ))) ≤ _
    rw [nearPatch_pole]
    exact infDist_upper_le_of_heightWall d ρ hρ f g hf hg η b hfg horder hη hηsmall hb ha hw0
      hside hxa hxw

end Disk

/-- The two wall radii of `heightHole_sandwich` never both lie in the
window `[a + δ, 2a)` of an admissible hole. -/
theorem heightHole_radii_not_admissible {a δ w : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    ¬ (a + δ ≤ 7/10*w ∧ a + (w + 10/7*a) < 2*a) := by
  rintro ⟨h1,h2⟩
  linarith

end ExtendibilityPaper.SectionNine.ReverseArmHeightWall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.wall_sub_le,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.wall_fderiv_lipschitz,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.exists_wall_cut,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.lens_vertical_dist,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightWall_contDiff,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightWall_lipschitz,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.one_le_norm_fderiv_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightWall_fderiv_lipschitz,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightWall_add_vertical,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.upperPatch_eq_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.lowerPatch_eq_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.equator_eq_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.exists_equator_point_of_small_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.infDist_upper_le_of_heightWall,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightHole_sandwich] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightHole_sandwich
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.heightWall_fderiv_lipschitz
