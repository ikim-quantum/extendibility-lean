import ExtendibilityPaper.SectionNine.MergingInnerCapTame

/-!
# The inner cap disk with a plateau reaching the trench wall

The inner cap disk of `MergingInnerCapDisk` is exact only where the distance
to the rest of the sphere is at least `2w`. Here the cutoff is driven by the
smoothed *margin*

  `(smoothDistance coCap (w/512) - smoothDistance cap ρ) / 2`,

half the excess of the distance to the rest of the sphere over the distance
to the cap. The new cutoff is one as soon as that excess is at least `w/32`
(and the distance to the cap lies in `[7w/8 + ρ, 9w/8 - ρ]`), and it is
supported where the excess is positive. The half-thickness `w`, hence the
height `w` of both faces, is unchanged.

The decisive statement is `mem_faceBody_iff_of_margin`: at every point whose
distance to the rest of the sphere exceeds its distance to the cap by `w/32`,
membership in the body is exactly `infDist · cap ≤ w`. No normal coordinates
enter this criterion. The body is again a literal smooth embedded closed disk,
now tame at radius `w/32768`.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

/-- Half the difference of two functions with Lipschitz differentials. -/
theorem C11.half_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : E → ℝ}
    {A : Set E} {Γ₁ Γ₂ : ℝ} (h₁ : C11 φ A 1 Γ₁) (h₂ : C11 ψ A 1 Γ₂) :
    C11 (fun z => 1/2 * (φ z - ψ z)) A 1 ((Γ₁ + Γ₂)/2) := by
  have hder : ∀ z, fderiv ℝ (fun z => 1/2 * (φ z - ψ z)) z =
      (1/2 : ℝ) • (fderiv ℝ φ z - fderiv ℝ ψ z) := fun z =>
    (((h₁.hasFDerivAt z).sub (h₂.hasFDerivAt z)).const_mul (1/2)).fderiv
  refine ⟨contDiff_const.mul (h₁.smooth.sub h₂.smooth), zero_le_one, fun z z' => ?_,
    fun z hz z' hz' => ?_⟩
  · have l₁ := h₁.lip z z'
    have l₂ := h₂.lip z z'
    have hform : 1/2 * (φ z - ψ z) - 1/2 * (φ z' - ψ z') =
        1/2 * ((φ z - φ z') - (ψ z - ψ z')) := by ring
    rw [hform, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have htri := abs_sub (φ z - φ z') (ψ z - ψ z')
    linarith
  · rw [hder z, hder z']
    have hsplit : (1/2 : ℝ) • (fderiv ℝ φ z - fderiv ℝ ψ z) -
        (1/2 : ℝ) • (fderiv ℝ φ z' - fderiv ℝ ψ z') =
        (1/2 : ℝ) • ((fderiv ℝ φ z - fderiv ℝ φ z') - (fderiv ℝ ψ z - fderiv ℝ ψ z')) := by module
    have d₁ := h₁.dlip z hz z' hz'
    have d₂ := h₂.dlip z hz z' hz'
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have htri := norm_sub_le (fderiv ℝ φ z - fderiv ℝ φ z') (fderiv ℝ ψ z - fderiv ℝ ψ z')
    calc
      _ ≤ 1/2 * (Γ₁ * dist z z' + Γ₂ * dist z z') :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add d₁ d₂)) (by norm_num)
      _ = (Γ₁ + Γ₂)/2 * dist z z' := by ring

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) (u : Bool)

theorem coCapImage_nonempty : (coCapImage F i u).Nonempty := by
  cases u
  · refine ⟨_, ⟨⟨EuclideanSpace.single i 1, by simp⟩, ?_, rfl⟩⟩
    change ¬ ((EuclideanSpace.single i (1:ℝ) : Ambient d) i ≤ -(1:ℝ)/2)
    norm_num
  · refine ⟨_, ⟨⟨-EuclideanSpace.single i 1, by simp⟩, ?_, rfl⟩⟩
    change ¬ ((1:ℝ)/2 ≤ (-EuclideanSpace.single i (1:ℝ) : Ambient d) i)
    norm_num

/-! ### One-variable facts for the two profiles -/

private theorem two_le_scaled {K w x : ℝ} (hw : 0 < w) (hK : 0 < K) (h : 2*w/K ≤ x) :
    2 ≤ x * (K/w) := by
  have he : x * (K/w) = x * K / w := by ring
  rw [he, le_div_iff₀ hw]
  rwa [div_le_iff₀ hK] at h

private theorem scaled_le_neg_two {K w x : ℝ} (hw : 0 < w) (hK : 0 < K) (h : x ≤ -(2*w/K)) :
    x * (K/w) ≤ -2 := by
  have he : x * (K/w) = x * K / w := by ring
  rw [he, div_le_iff₀ hw]
  have h' : 2*w/K ≤ -x := by linarith
  rw [div_le_iff₀ hK] at h'
  linarith

private theorem fwindow_eq_one {w v : ℝ} (hw : 0 < w) (hlo : 7*w/8 ≤ v) (hhi : v ≤ 9*w/8) :
    windowProfile (13*w/16) (19*w/16) (32/w) v = 1 := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (by norm_num) (x := v - 13*w/16) (by linarith)),
    ramp_of_ge (two_le_scaled hw (by norm_num) (x := 19*w/16 - v) (by linarith))]
  norm_num

private theorem fwindow_of_le {w v : ℝ} (hw : 0 < w) (h : v ≤ w) :
    windowProfile (13*w/16) (19*w/16) (32/w) v = ramp ((v - 13*w/16) * (32/w)) := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (by norm_num) (x := 19*w/16 - v) (by linarith))]
  ring

private theorem fwindow_of_ge {w v : ℝ} (hw : 0 < w) (h : w ≤ v) :
    windowProfile (13*w/16) (19*w/16) (32/w) v = ramp ((19*w/16 - v) * (32/w)) := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (by norm_num) (x := v - 13*w/16) (by linarith))]
  ring

private theorem fwindow_nonneg {w : ℝ} (hw : 0 < w) (v : ℝ) :
    0 ≤ windowProfile (13*w/16) (19*w/16) (32/w) v := by
  rcases le_total v w with h | h
  · rw [fwindow_of_le hw h]; exact ramp_nonneg _
  · rw [fwindow_of_ge hw h]; exact ramp_nonneg _

private theorem fwindow_le_one {w : ℝ} (hw : 0 < w) (v : ℝ) :
    windowProfile (13*w/16) (19*w/16) (32/w) v ≤ 1 := by
  rcases le_total v w with h | h
  · rw [fwindow_of_le hw h]; exact ramp_le_one _
  · rw [fwindow_of_ge hw h]; exact ramp_le_one _

private theorem fwindow_eq_zero_of_le {w v : ℝ} (hw : 0 < w) (h : v ≤ 3*w/4) :
    windowProfile (13*w/16) (19*w/16) (32/w) v = 0 := by
  rw [fwindow_of_le hw (by linarith),
    ramp_of_le (scaled_le_neg_two hw (by norm_num) (x := v - 13*w/16) (by linarith))]

private theorem fwindow_eq_zero_of_ge {w v : ℝ} (hw : 0 < w) (h : 5*w/4 ≤ v) :
    windowProfile (13*w/16) (19*w/16) (32/w) v = 0 := by
  rw [fwindow_of_ge hw (by linarith),
    ramp_of_le (scaled_le_neg_two hw (by norm_num) (x := 19*w/16 - v) (by linarith))]

private theorem abs_le_one_of_mem' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg h0]; exact h1

/-! ### The margin cutoff -/

variable (w ρ : ℝ) (hw : 0 < w) (hρ : 0 < ρ)

/-- The smoothed distance to the rest of the sphere, at the fine fixed kernel `w/512`. -/
def faceCoDistance : Ambient d → ℝ := smoothDistance (coCapImage F i u) (w/512) (by positivity)

theorem faceCoDistance_error (z : Ambient d) :
    |faceCoDistance F i u w hw z - infDist z (coCapImage F i u)| ≤ w/512 :=
  smoothDistance_error_le _ _ _ z

/-- Half the smoothed excess of the distance to the rest of the sphere over the
distance to the cap. It is `1`-Lipschitz. -/
def faceMargin (z : Ambient d) : ℝ :=
  1/2 * (faceCoDistance F i u w hw z - smoothDistance (capImage F i u) ρ hρ z)

/-- The cutoff: one where the margin is at least `3w/256` and the smoothed cap distance
is in `[7w/8, 9w/8]`; zero where the margin is at most `w/256` or the smoothed cap
distance is outside `[3w/4, 5w/4]`. -/
def faceCutoff (z : Ambient d) : ℝ :=
  upProfile (w/128) (512/w) (faceMargin F i u w ρ hw hρ z) *
    windowProfile (13*w/16) (19*w/16) (32/w) (smoothDistance (capImage F i u) ρ hρ z)

theorem contDiff_faceCutoff : ContDiff ℝ ∞ (faceCutoff F i u w ρ hw hρ) := by
  unfold faceCutoff faceMargin
  exact ((contDiff_upProfile _ _).comp (contDiff_const.mul
    ((contDiff_smoothDistance _ _ _).sub (contDiff_smoothDistance _ _ _)))).mul
    ((contDiff_windowProfile _ _ _).comp (contDiff_smoothDistance _ _ _))

theorem faceCutoff_nonneg (z : Ambient d) : 0 ≤ faceCutoff F i u w ρ hw hρ z :=
  mul_nonneg (ramp_nonneg _) (fwindow_nonneg hw _)

theorem faceCutoff_le_one (z : Ambient d) : faceCutoff F i u w ρ hw hρ z ≤ 1 := by
  unfold faceCutoff
  calc
    _ ≤ 1 * 1 := mul_le_mul (ramp_le_one _) (fwindow_le_one hw _) (fwindow_nonneg hw _) zero_le_one
    _ = 1 := one_mul 1

theorem faceCutoff_eq_one {z : Ambient d} (hm : 3*w/256 ≤ faceMargin F i u w ρ hw hρ z)
    (hlo : 7*w/8 ≤ smoothDistance (capImage F i u) ρ hρ z)
    (hhi : smoothDistance (capImage F i u) ρ hρ z ≤ 9*w/8) :
    faceCutoff F i u w ρ hw hρ z = 1 := by
  rw [faceCutoff, upProfile,
    ramp_of_ge (two_le_scaled hw (by norm_num) (x := faceMargin F i u w ρ hw hρ z - w/128)
      (by linarith)),
    fwindow_eq_one hw hlo hhi, one_mul]

theorem faceCutoff_ne_zero {z : Ambient d} (hz : faceCutoff F i u w ρ hw hρ z ≠ 0) :
    w/256 ≤ faceMargin F i u w ρ hw hρ z ∧
    3*w/4 ≤ smoothDistance (capImage F i u) ρ hρ z ∧
    smoothDistance (capImage F i u) ρ hρ z ≤ 5*w/4 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    apply hz
    rw [faceCutoff, upProfile,
      ramp_of_le (scaled_le_neg_two hw (by norm_num) (x := faceMargin F i u w ρ hw hρ z - w/128)
        (by linarith)), zero_mul]
  · by_contra hlt
    apply hz
    rw [faceCutoff, fwindow_eq_zero_of_le hw (by linarith), mul_zero]
  · by_contra hlt
    apply hz
    rw [faceCutoff, fwindow_eq_zero_of_ge hw (by linarith), mul_zero]

theorem c11_faceCoDistance (A : Set (Ambient d)) :
    C11 (faceCoDistance F i u w hw) A 1 ((mollifierSecondDerivativeConstant d : ℝ)/(w/512)) := by
  refine ⟨contDiff_smoothDistance _ _ _, zero_le_one, fun z z' => ?_, fun z _ z' _ => ?_⟩
  · have h := (lipschitz_smoothDistance (coCapImage F i u) (w/512) (by positivity)).dist_le_mul z z'
    rwa [Real.dist_eq, NNReal.coe_one] at h
  · have h := (lipschitz_fderiv_smoothDistance_global (coCapImage F i u) (w/512)
      (by positivity)).dist_le_mul z z'
    rw [dist_eq_norm] at h
    have hc : ((mollifierSecondDerivativeConstant d / NNReal.mk (w/512) (by positivity) : ℝ≥0) : ℝ) =
        (mollifierSecondDerivativeConstant d : ℝ)/(w/512) :=
      NNReal.coe_div (mollifierSecondDerivativeConstant d) (NNReal.mk (w/512) (by positivity))
    exact h.trans (le_of_eq (congrArg (fun x : ℝ => x * dist z z') hc))

/-- Explicit first and second order constants of the margin cutoff. -/
theorem c11_faceCutoff {A : Set (Ambient d)} {Γ : ℝ}
    (hf : C11 (smoothDistance (capImage F i u) ρ hρ) A 1 Γ) :
    C11 (faceCutoff F i u w ρ hw hρ) A (544/w)
      ((4*(512/w)^2 + 512/w*((((mollifierSecondDerivativeConstant d : ℝ)/(w/512)) + Γ)/2)) +
        (8*(32/w)^2 + 32/w*Γ) + 2*(512/w)*(32/w)) := by
  have hk : (0:ℝ) ≤ 512/w := by positivity
  have hk₂ : (0:ℝ) ≤ 32/w := by positivity
  have hm : C11 (faceMargin F i u w ρ hw hρ) A 1
      ((((mollifierSecondDerivativeConstant d : ℝ)/(w/512)) + Γ)/2) :=
    (c11_faceCoDistance F i u w hw A).half_sub hf
  have h1 := hm.comp_profile (contDiff_upProfile (w/128) (512/w))
    (hasDerivAt_upProfile (w/128) (512/w)) (abs_upSlope_le hk _) (abs_upSlope_sub_le hk _)
    (abs_upProfile_sub_le hk _)
  have h2 := hf.comp_profile (contDiff_windowProfile (13*w/16) (19*w/16) (32/w))
    (hasDerivAt_windowProfile (13*w/16) (19*w/16) (32/w)) (abs_windowSlope_le hk₂ _ _)
    (abs_windowSlope_sub_le hk₂ _ _) (abs_windowProfile_sub_le hk₂ _ _)
  have h := h1.mul h2 (fun z => abs_le_one_of_mem' (ramp_nonneg _) (ramp_le_one _))
    (fun z => abs_le_one_of_mem' (fwindow_nonneg hw _) (fwindow_le_one hw _))
  exact h.weaken (le_of_eq (by ring)) le_rfl

theorem norm_fderiv_faceCutoff_le (z : Ambient d) :
    ‖fderiv ℝ (faceCutoff F i u w ρ hw hρ) z‖ ≤ 544/w :=
  (c11_faceCutoff F i u w ρ hw hρ (c11_capDistance_empty F i u ρ hρ)).norm_fderiv_le z

/-- The support of the margin cutoff lies in the region where the exact distance to the
cap is a smooth signed height. -/
theorem tsupport_faceCutoff_subset {s : ℝ} (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) :
    tsupport (faceCutoff F i u w ρ hw hρ) ⊆ exactRegion F i u s := by
  let C : Set (Ambient d) :=
    {z | w/256 ≤ faceMargin F i u w ρ hw hρ z} ∩
      ({z | 3*w/4 ≤ smoothDistance (capImage F i u) ρ hρ z} ∩
        {z | smoothDistance (capImage F i u) ρ hρ z ≤ 5*w/4})
  have hcm : Continuous (faceMargin F i u w ρ hw hρ) := by
    unfold faceMargin
    exact continuous_const.mul (((contDiff_smoothDistance _ _ _).continuous).sub
      (contDiff_smoothDistance _ _ _).continuous)
  have hC : IsClosed C :=
    (isClosed_le continuous_const hcm).inter
      ((isClosed_le continuous_const (contDiff_smoothDistance _ _ _).continuous).inter
        (isClosed_le (contDiff_smoothDistance _ _ _).continuous continuous_const))
  have hsub : Function.support (faceCutoff F i u w ρ hw hρ) ⊆ C := fun z hz =>
    faceCutoff_ne_zero F i u w ρ hw hρ hz
  intro z hz
  obtain ⟨hN, hlo, hhi⟩ := closure_minimal hsub hC hz
  change w/256 ≤ 1/2 * (faceCoDistance F i u w hw z - smoothDistance (capImage F i u) ρ hρ z) at hN
  change 3*w/4 ≤ smoothDistance (capImage F i u) ρ hρ z at hlo
  change smoothDistance (capImage F i u) ρ hρ z ≤ 5*w/4 at hhi
  have eN := abs_le.mp (faceCoDistance_error F i u w hw z)
  have eS := abs_le.mp (smoothDistance_error_le (capImage F i u) ρ hρ z)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The body and the margin criterion -/

/-- The defining function of the inner cap disk with the wide plateau. -/
def faceFunction : Ambient d → ℝ :=
  blend (capImage F i u) ρ hρ (faceCutoff F i u w ρ hw hρ)

/-- The inner cap body with the wide plateau. -/
def faceBody : Set (Ambient d) := {z | faceFunction F i u w ρ hw hρ z ≤ w}

theorem faceBody_subset_cthickening :
    faceBody F i u w ρ hw hρ ⊆ cthickening (w + ρ) (capImage F i u) :=
  blend_sublevel_subset_cthickening hρ (faceCutoff_nonneg F i u w ρ hw hρ)
    (faceCutoff_le_one F i u w ρ hw hρ) (isCompact_capImage F i u) (capImage_nonempty F i u)

theorem cthickening_subset_faceBody (hρw : ρ ≤ w) :
    cthickening (w - ρ) (capImage F i u) ⊆ faceBody F i u w ρ hw hρ :=
  cthickening_subset_blend_sublevel hρ (faceCutoff_nonneg F i u w ρ hw hρ)
    (faceCutoff_le_one F i u w ρ hw hρ) (isCompact_capImage F i u) hρw

theorem abs_faceFunction_sub_le (z : Ambient d) :
    |faceFunction F i u w ρ hw hρ z - infDist z (capImage F i u)| ≤ ρ :=
  abs_blend_sub_le _ ρ hρ (faceCutoff_nonneg F i u w ρ hw hρ z) (faceCutoff_le_one F i u w ρ hw hρ z)

/-- **Exactness from the margin.** Where the distance to the rest of the sphere exceeds
the distance to the cap by `w/32`, and the latter is within `w/8 - ρ` of `w`, the
defining function is the exact distance to the cap. -/
theorem faceFunction_eq_of_margin (hρw : ρ ≤ w/16384) {z : Ambient d}
    (hm : infDist z (capImage F i u) + w/32 ≤ infDist z (coCapImage F i u))
    (hlo : 7*w/8 + ρ ≤ infDist z (capImage F i u))
    (hhi : infDist z (capImage F i u) ≤ 9*w/8 - ρ) :
    faceFunction F i u w ρ hw hρ z = infDist z (capImage F i u) := by
  have eN := abs_le.mp (faceCoDistance_error F i u w hw z)
  have eS := abs_le.mp (smoothDistance_error_le (capImage F i u) ρ hρ z)
  have hone := faceCutoff_eq_one F i u w ρ hw hρ (z := z)
    (by unfold faceMargin; linarith) (by linarith) (by linarith)
  rw [faceFunction, blend_of_one _ ρ hρ hone]

/-- **The margin criterion.** At every point whose distance to the rest of the sphere
exceeds its distance to the cap by `w/32`, the body is exactly the closed
`w`-neighbourhood of the cap. -/
theorem mem_faceBody_iff_of_margin (hρw : ρ ≤ w/16384) {z : Ambient d}
    (hm : infDist z (capImage F i u) + w/32 ≤ infDist z (coCapImage F i u)) :
    z ∈ faceBody F i u w ρ hw hρ ↔ infDist z (capImage F i u) ≤ w := by
  have herr := abs_le.mp (abs_faceFunction_sub_le F i u w ρ hw hρ z)
  change faceFunction F i u w ρ hw hρ z ≤ w ↔ _
  by_cases hmid : 7*w/8 + ρ ≤ infDist z (capImage F i u) ∧ infDist z (capImage F i u) ≤ 9*w/8 - ρ
  · rw [faceFunction_eq_of_margin F i u w ρ hw hρ hρw hm hmid.1 hmid.2]
  · rcases not_and_or.mp hmid with hsmall | hlarge
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith

/-- On the margin region the level of the defining function is the level of the distance. -/
theorem faceFunction_eq_iff_of_margin (hρw : ρ ≤ w/16384) {z : Ambient d}
    (hm : infDist z (capImage F i u) + w/32 ≤ infDist z (coCapImage F i u)) :
    faceFunction F i u w ρ hw hρ z = w ↔ infDist z (capImage F i u) = w := by
  have herr := abs_le.mp (abs_faceFunction_sub_le F i u w ρ hw hρ z)
  by_cases hmid : 7*w/8 + ρ ≤ infDist z (capImage F i u) ∧ infDist z (capImage F i u) ≤ 9*w/8 - ρ
  · rw [faceFunction_eq_of_margin F i u w ρ hw hρ hρw hm hmid.1 hmid.2]
  · rcases not_and_or.mp hmid with hsmall | hlarge
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith

/-! ### Smooth disk and uniform tameness -/

section Tame
variable {w ρ} {s : ℝ}

include hw hρ in
private theorem face_constant_bound {c : ℝ} (hc0 : 0 ≤ c) (hρd : ρ * (1 + c) ≤ w/16384) :
    24/w + 8*ρ*(544/w)/w + ρ*((4*(512/w)^2 + 512/w*((c/(w/512) + 8/w)/2)) +
      (8*(32/w)^2 + 32/w*(8/w)) + 2*(512/w)*(32/w)) + 2*(544/w) ≤ 2048/w := by
  have hpc := mul_nonneg hρ.le hc0
  have h1 : ρ/w ≤ 1/16384 := by rw [div_le_iff₀ hw]; linarith
  have h2 : ρ*c/w ≤ 1/16384 := by rw [div_le_iff₀ hw]; linarith
  have key : 24/w + 8*ρ*(544/w)/w + ρ*((4*(512/w)^2 + 512/w*((c/(w/512) + 8/w)/2)) +
      (8*(32/w)^2 + 32/w*(8/w)) + 2*(512/w)*(32/w)) + 2*(544/w) =
      (1112 + 1096192*(ρ/w) + 131072*(ρ*c/w))/w := by
    field_simp
    ring
  rw [key]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

include hw in
/-- **The wide-plateau inner cap body is a literal smooth embedded closed disk, tame at
radius `w/32768`.** -/
theorem exists_tame_faceDisk (ht : F.IsTameBoundary s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ w/16384) :
    ∃ D : SmoothDiskEmbedding d, D.image = faceBody F i u w ρ hw hρ ∧
      D.IsTameBoundary (w/32768) ∧
      frontier D.image = {z | faceFunction F i u w ρ hw hρ z = w} ∧
      interior D.image = {z | faceFunction F i u w ρ hw hρ z < w} := by
  have hc0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
  have hρw : ρ ≤ w/16384 := by
    have := mul_nonneg hρ.le hc0
    linarith
  have hreach := cap_reach F i ht u hΓ
  obtain ⟨D₀, hD₀⟩ := cap_sublevel_disk F i ht u hΓ hw hws hρ (by linarith : ρ ≤ w/1024)
  obtain ⟨_, ν, curv, tube⟩ := ht
  have hχ := contDiff_faceCutoff F i u w ρ hw hρ
  have h0 := faceCutoff_nonneg F i u w ρ hw hρ
  have h1 := faceCutoff_le_one F i u w ρ hw hρ
  have hL := norm_fderiv_faceCutoff_le F i u w ρ hw hρ
  have hρL : ρ * (544/w) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hw]
    linarith
  have hO := isOpen_exactRegion F i u s
  have hsupp := tsupport_faceCutoff_subset F i u w ρ hw hρ hws hρw
  have hd := contDiffOn_infDist_capImage F i u ν curv tube
  have hS := isCompact_capImage F i u
  have hsmooth : ContDiff ℝ ∞ (faceFunction F i u w ρ hw hρ) :=
    contDiff_blend _ ρ hρ hχ hO hsupp hd
  have hgrad : ∀ z, faceFunction F i u w ρ hw hρ z = w →
      (3/16 : ℝ) ≤ ‖fderiv ℝ (faceFunction F i u w ρ hw hρ) z‖ := fun z hz =>
    norm_fderiv_blend_ge hS s hreach hw hws hρ hρw hχ h0 h1 hL hρL hO hsupp hd hz
  have hfront : frontier (faceBody F i u w ρ hw hρ) = {z | faceFunction F i u w ρ hw hρ z = w} :=
    frontier_blend_sublevel hS s hreach hw hws hρ hρw hχ h0 h1 hL hρL hO hsupp hd
  obtain ⟨H, hH, _⟩ := exists_diffeomorph_blend_sublevel hS s hreach hw hws hρ hρw hχ h0 h1 hL hρL
    hO hsupp hd (capImage_nonempty F i u)
  have himage : (D₀.postcompose H).image = faceBody F i u w ρ hw hρ := by
    rw [SmoothDiskEmbedding.postcompose_image, hD₀]
    exact hH
  have hb : range (D₀.postcompose H).boundaryMap = {z | faceFunction F i u w ρ hw hρ z = w} := by
    rw [SmoothDiskEmbedding.boundaryMap_range_eq_frontier, himage]
    exact hfront
  have hc := c11_faceCutoff F i u w ρ hw hρ
    (c11_capDistance_band F i u hw hρ hreach hws (by linarith))
  have hΛ := face_constant_bound hw hρ hc0 hρd
  have hM : 0 ≤ (4*(512/w)^2 + 512/w*((((mollifierSecondDerivativeConstant d : ℝ)/(w/512)) +
      8/w)/2)) + (8*(32/w)^2 + 32/w*(8/w)) + 2*(512/w)*(32/w) := by positivity
  have hκΛ : 16 * (w/32768) * (2048/w) ≤ 1 := by
    have : 16 * (w/32768) * (2048/w) = 1 := by field_simp; ring
    linarith
  refine ⟨D₀.postcompose H, himage, ?_, by rw [himage]; exact hfront, ?_⟩
  · apply (D₀.postcompose H).isTameBoundary_of_boundary_eq_level hsmooth
      (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/16) (hgrad x hx)) hb
      (by positivity : 0 < w/32768)
    · intro x hx v
      have hn : ‖fderiv ℝ (SmoothLevel.normal (faceFunction F i u w ρ hw hρ)) x‖ ≤ 16 * (2048/w) :=
        norm_fderiv_blend_normal_le hS s hreach hw hws hρ hρw h0 h1 hc hρL hO hsupp hd hM hΛ hx
      have hv := (fderiv ℝ (SmoothLevel.normal (faceFunction F i u w ρ hw hρ)) x).le_opNorm v
      calc
        _ ≤ w/32768 * (16 * (2048/w) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v)))
            (by positivity)
        _ = ‖v‖ := by field_simp; ring
    · exact blendLevel_normalMap_injOn hS s hreach hw hws hρ hρw h0 h1 hc hρL hO hsupp hd hM hΛ
        (by linarith) hκΛ
  · rw [himage]
    exact SmoothLevel.interior_closedSublevel hsmooth.continuous (fun z hz hzero => by
      have h := hgrad z hz
      rw [hzero, norm_zero] at h
      norm_num at h)

end Tame

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.C11.half_sub,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.c11_faceCutoff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tsupport_faceCutoff_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_subset_cthickening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cthickening_subset_faceBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceFunction_eq_of_margin,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_faceBody_iff_of_margin,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceFunction_eq_iff_of_margin,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_tame_faceDisk] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
