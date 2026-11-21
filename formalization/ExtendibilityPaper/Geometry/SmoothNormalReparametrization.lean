import ExtendibilityPaper.Geometry.NormalGraphReparametrization
import ExtendibilityPaper.Geometry.SmoothDistance
import ExtendibilityPaper.Geometry.SmoothNearIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A concrete smooth compactly supported normal-coordinate shift

A radius-b/4 normalized convolution smooths the radius-b tent. Dividing by
its actual value at zero makes the cutoff exactly one there. Quantitative
convolution estimates give a global derivative bound and construct a smooth
global inverse for every shift of size at most b/2.
-/

noncomputable section
open Set Metric Topology MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff Convolution Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothNormalReparametrization

open NormalGraphReparametrization (tent tent_zero tent_nonneg tent_le_one tent_eq_zero tent_lipschitz)

variable {b : ℝ} (hb : 0 < b)

/-- The actual radius-b/4 mollification of the radius-b tent. -/
def mollifiedTent : ℝ → ℝ :=
  normalizedConvolution (distanceMollifier (b/4) (by positivity)) (tent b)

theorem contDiff_mollifiedTent : ContDiff ℝ ∞ (mollifiedTent hb) :=
  normalizedConvolution_contDiff _ (tent_lipschitz hb).continuous.locallyIntegrable

theorem lipschitz_mollifiedTent :
    LipschitzWith ⟨b⁻¹,inv_nonneg.mpr hb.le⟩ (mollifiedTent hb) :=
  normalizedConvolution_lipschitz _ (tent_lipschitz hb)

theorem mollifiedTent_error (t : ℝ) : |mollifiedTent hb t-tent b t| ≤ 1/4 := by
  have h := dist_normalizedConvolution_le (distanceMollifier (b/4) (by positivity))
    (tent_lipschitz hb) t
  change dist (mollifiedTent hb t) (tent b t) ≤ b⁻¹*(b/4) at h
  simpa only [Real.dist_eq,show b⁻¹*(b/4) = 1/4 by field_simp] using h

theorem mollifiedTent_zero_ge : 3/4 ≤ mollifiedTent hb 0 := by
  have h := (abs_le.mp (mollifiedTent_error hb 0)).1
  rw [tent_zero] at h
  linarith

theorem mollifiedTent_zero_pos : 0 < mollifiedTent hb 0 :=
  lt_of_lt_of_le (by norm_num) (mollifiedTent_zero_ge hb)

theorem mollifiedTent_nonneg (t : ℝ) : 0 ≤ mollifiedTent hb t := by
  unfold mollifiedTent normalizedConvolution
  rw [convolution_def]
  apply integral_nonneg
  intro u
  exact mul_nonneg ((distanceMollifier (b/4) (by positivity)).nonneg_normed u)
    (tent_nonneg b (t-u))

theorem mollifiedTent_le_one (t : ℝ) : mollifiedTent hb t ≤ 1 := by
  let φ : ContDiffBump (0 : ℝ) := distanceMollifier (b/4) (by positivity)
  have hi : Integrable (fun u => φ.normed volume u * tent b (t-u)) volume := by
    simpa only [lsmul_apply,smul_eq_mul] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
        (tent_lipschitz hb).continuous.locallyIntegrable t).integrable
  change (∫ u, φ.normed volume u * tent b (t-u)) ≤ 1
  calc
    _ ≤ ∫ u, φ.normed volume u := integral_mono hi φ.integrable_normed
      (fun u => (mul_le_mul_of_nonneg_left (tent_le_one hb (t-u))
        (φ.nonneg_normed u)).trans_eq (mul_one _))
    _ = 1 := φ.integral_normed

/-- The support grows by exactly the chosen kernel radius. -/
theorem mollifiedTent_eq_zero {t : ℝ} (ht : 5*b/4 ≤ |t|) : mollifiedTent hb t = 0 := by
  let φ : ContDiffBump (0 : ℝ) := distanceMollifier (b/4) (by positivity)
  change (∫ u, φ.normed volume u * tent b (t-u)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_cases hu : u ∈ ball (0 : ℝ) φ.rOut
  · have hu' : |u| < b/4 := by simpa only [φ,distanceMollifier,mem_ball,Real.dist_eq,sub_zero] using hu
    have htri : |t| ≤ |t-u|+|u| := by
      simpa only [sub_add_cancel] using abs_add_le (t-u) u
    simp only [tent_eq_zero hb (by linarith : b ≤ |t-u|),mul_zero,Pi.zero_apply]
  · have hz : φ.normed volume u = 0 := by
      apply Function.notMem_support.mp
      rwa [φ.support_normed_eq]
    simp only [hz,zero_mul,Pi.zero_apply]

/-- The normalized smooth cutoff, with value exactly one at the origin. -/
def cutoff (t : ℝ) : ℝ := mollifiedTent hb t / mollifiedTent hb 0

@[simp] theorem cutoff_zero : cutoff hb 0 = 1 := div_self (ne_of_gt (mollifiedTent_zero_pos hb))

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff hb) :=
  (contDiff_mollifiedTent hb).div_const _

theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff hb t :=
  div_nonneg (mollifiedTent_nonneg hb t) (mollifiedTent_zero_pos hb).le

theorem cutoff_le (t : ℝ) : cutoff hb t ≤ 4/3 := by
  apply (div_le_iff₀ (mollifiedTent_zero_pos hb)).mpr
  nlinarith [mollifiedTent_le_one hb t,mollifiedTent_zero_ge hb]

theorem cutoff_eq_zero {t : ℝ} (ht : 5*b/4 ≤ |t|) : cutoff hb t = 0 := by
  simp only [cutoff,mollifiedTent_eq_zero hb ht,zero_div]

theorem cutoff_hasCompactSupport : HasCompactSupport (cutoff hb) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -5*b/4) (b := 5*b/4))
  intro t ht
  have hn : |t| < 5*b/4 := by
    by_contra h
    exact ht (cutoff_eq_zero hb (le_of_not_gt h))
  constructor <;> linarith [(abs_lt.mp hn).1,(abs_lt.mp hn).2]

theorem lipschitz_cutoff :
    LipschitzWith ⟨4/(3*b),by positivity⟩ (cutoff hb) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hraw := (lipschitz_mollifiedTent hb).dist_le_mul x y
  have hm := mollifiedTent_zero_pos hb
  have hcoef : b⁻¹ / mollifiedTent hb 0 ≤ 4/(3*b) := by
    apply (div_le_iff₀ hm).mpr
    rw [show 4/(3*b)*mollifiedTent hb 0 = (4*mollifiedTent hb 0)/(3*b) by ring]
    apply (le_div_iff₀ (by positivity : 0 < 3*b)).mpr
    have hcancel : b⁻¹*(3*b) = 3 := by field_simp
    rw [hcancel]
    nlinarith [mollifiedTent_zero_ge hb]
  calc
    dist (cutoff hb x) (cutoff hb y) = dist (mollifiedTent hb x) (mollifiedTent hb y) /
        mollifiedTent hb 0 := by
      rw [Real.dist_eq,Real.dist_eq,cutoff,cutoff,← sub_div,abs_div,abs_of_pos hm]
    _ ≤ (b⁻¹ * dist x y) / mollifiedTent hb 0 := div_le_div_of_nonneg_right hraw hm.le
    _ = (b⁻¹ / mollifiedTent hb 0) * dist x y := by ring
    _ ≤ (4/(3*b))*dist x y := mul_le_mul_of_nonneg_right hcoef dist_nonneg

/-- The actual smooth scalar normal motion. -/
def reparametrize (a t : ℝ) : ℝ := t + a*cutoff hb t

@[simp] theorem reparametrize_zero (a : ℝ) : reparametrize hb a 0 = a := by
  simp [reparametrize]

@[simp] theorem reparametrize_zero_height (t : ℝ) : reparametrize hb 0 t = t := by
  simp [reparametrize]

theorem reparametrize_eq_self (a : ℝ) {t : ℝ} (ht : 5*b/4 ≤ |t|) :
    reparametrize hb a t = t := by simp [reparametrize,cutoff_eq_zero hb ht]

theorem contDiff_reparametrize : ContDiff ℝ ∞ (fun p : ℝ × ℝ => reparametrize hb p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.mul ((contDiff_cutoff hb).comp contDiff_snd))

theorem contDiff_reparametrize_height (a : ℝ) : ContDiff ℝ ∞ (reparametrize hb a) :=
  contDiff_id.add (contDiff_const.mul (contDiff_cutoff hb))

theorem displacement_lipschitz (a : ℝ) (ha : |a| ≤ b/2) :
    LipschitzWith (2/3 : ℝ≥0) (fun t => reparametrize hb a t-t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (lipschitz_cutoff hb).dist_le_mul x y
  have hc : |a| *(4/(3*b)) ≤ 2/3 := by
    rw [show |a| *(4/(3*b)) = (4*|a|)/(3*b) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 3*b)).mpr
    nlinarith
  simp only [reparametrize,add_sub_cancel_left,Real.dist_eq,← mul_sub,abs_mul] at h ⊢
  calc
    _ ≤ |a| * ((4/(3*b))*|x-y|) := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = (|a| *(4/(3*b)))*|x-y| := by ring
    _ ≤ (2/3)*|x-y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The uniform strict contraction bound constructs an actual global inverse. -/
def homeomorph (a : ℝ) (ha : |a| ≤ b/2) : ℝ ≃ₜ ℝ :=
  perturbationHomeomorph (reparametrize hb a) (by norm_num : (2/3 : ℝ≥0) < 1)
    (displacement_lipschitz hb a ha)

@[simp] theorem homeomorph_apply (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    homeomorph hb a ha t = reparametrize hb a t := rfl

theorem contDiff_homeomorph_symm (a : ℝ) (ha : |a| ≤ b/2) :
    ContDiff ℝ ∞ (homeomorph hb a ha).symm :=
  perturbationHomeomorph_contDiff_symm (by norm_num : (2/3 : ℝ≥0) < 1)
    (displacement_lipschitz hb a ha) (contDiff_reparametrize_height hb a)

/-- The smooth inverse is part of an actual diffeomorphism. -/
def diffeomorph (a : ℝ) (ha : |a| ≤ b/2) :
    Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ :=
  perturbationDiffeomorph (reparametrize hb a) (by norm_num : (2/3 : ℝ≥0) < 1)
    (displacement_lipschitz hb a ha) (contDiff_reparametrize_height hb a)

@[simp] theorem diffeomorph_apply (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    diffeomorph hb a ha t = reparametrize hb a t := rfl

/-- The actual derivative is uniformly positive; even the closed height
range |a| ≤ b/2 retains the margin 1/3. -/
theorem deriv_reparametrize_ge (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    1/3 ≤ deriv (reparametrize hb a) t := by
  have hnorm := norm_deriv_le_of_lipschitz (x₀ := t) (displacement_lipschitz hb a ha)
  have hd := (contDiff_reparametrize_height hb a).differentiable (by simp) t
  change ‖deriv (reparametrize hb a-id) t‖ ≤ (2/3 : ℝ≥0) at hnorm
  rw [deriv_sub hd differentiableAt_id,deriv_id] at hnorm
  have hlow := (abs_le.mp (show |deriv (reparametrize hb a) t-1| ≤ 2/3 by
    simpa only [Real.norm_eq_abs,NNReal.coe_div,NNReal.coe_ofNat] using hnorm)).1
  linarith

theorem strictMono_reparametrize (a : ℝ) (ha : |a| ≤ b/2) :
    StrictMono (reparametrize hb a) :=
  strictMono_of_deriv_pos (fun t => lt_of_lt_of_le (by norm_num) (deriv_reparametrize_ge hb a ha t))

theorem reparametrize_le_height_iff (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    reparametrize hb a t ≤ a ↔ t ≤ 0 := by
  simpa only [reparametrize_zero] using (strictMono_reparametrize hb a ha).le_iff_le (a := t) (b := 0)

theorem abs_reparametrize_lt_iff (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    |reparametrize hb a t| < 5*b/4 ↔ |t| < 5*b/4 := by
  have hrad : 0 < 5*b/4 := by positivity
  have hl := reparametrize_eq_self hb a (t := -(5*b/4)) (by rw [abs_neg,abs_of_pos hrad])
  have hu := reparametrize_eq_self hb a (t := 5*b/4) (by rw [abs_of_pos hrad])
  have hleft := (strictMono_reparametrize hb a ha).lt_iff_lt (a := -(5*b/4)) (b := t)
  have hright := (strictMono_reparametrize hb a ha).lt_iff_lt (a := t) (b := 5*b/4)
  rw [hl] at hleft
  rw [hu] at hright
  rw [abs_lt,abs_lt]
  exact and_congr hleft hright

theorem homeomorph_symm_eq_self (a : ℝ) (ha : |a| ≤ b/2) {t : ℝ}
    (ht : 5*b/4 ≤ |t|) : (homeomorph hb a ha).symm t = t := by
  apply (homeomorph hb a ha).injective
  rw [Homeomorph.apply_symm_apply,homeomorph_apply,reparametrize_eq_self hb a ht]

/-- Any larger normal-coordinate band is preserved exactly as well. -/
theorem abs_reparametrize_lt_iff_of_support_le (a : ℝ) (ha : |a| ≤ b/2)
    {B : ℝ} (hB : 5*b/4 ≤ B) (t : ℝ) :
    |reparametrize hb a t| < B ↔ |t| < B := by
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hl := reparametrize_eq_self hb a (t := -B) (by simpa only [abs_neg,abs_of_pos hpos] using hB)
  have hu := reparametrize_eq_self hb a (t := B) (by simpa only [abs_of_pos hpos] using hB)
  have hleft := (strictMono_reparametrize hb a ha).lt_iff_lt (a := -B) (b := t)
  have hright := (strictMono_reparametrize hb a ha).lt_iff_lt (a := t) (b := B)
  rw [hl] at hleft
  rw [hu] at hright
  rw [abs_lt,abs_lt]
  exact and_congr hleft hright

theorem hasCompactSupport_displacement (a : ℝ) :
    HasCompactSupport (fun t => reparametrize hb a t-t) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -5*b/4) (b := 5*b/4))
  intro t ht
  have hn : |t| < 5*b/4 := by
    by_contra h
    exact ht (by change reparametrize hb a t-t = 0; rw [reparametrize_eq_self hb a (le_of_not_gt h),sub_self])
  constructor <;> linarith [(abs_lt.mp hn).1,(abs_lt.mp hn).2]

theorem dist_reparametrize_height_le (a c t : ℝ) :
    dist (reparametrize hb a t) (reparametrize hb c t) ≤ (4/3)*dist a c := by
  rw [Real.dist_eq,Real.dist_eq]
  have he : reparametrize hb a t-reparametrize hb c t = (a-c)*cutoff hb t := by
    simp only [reparametrize]
    ring
  rw [he,abs_mul,abs_of_nonneg (cutoff_nonneg hb t)]
  calc
    _ ≤ |a-c| *(4/3) := mul_le_mul_of_nonneg_left (cutoff_le hb t) (abs_nonneg _)
    _ = (4/3)*|a-c| := mul_comm _ _

/-- Uniform stability of the inverse, also when the shift parameter varies. -/
theorem dist_inverse_le (a c : ℝ) (ha : |a| ≤ b/2) (hc : |c| ≤ b/2) (t s : ℝ) :
    dist ((homeomorph hb a ha).symm t) ((homeomorph hb c hc).symm s) ≤
      4*dist a c+3*dist t s := by
  let ea := homeomorph hb a ha
  let ec := homeomorph hb c hc
  have hbound := perturbation_inverse_bound (reparametrize hb a)
    (by norm_num : (2/3 : ℝ≥0) < 1) (displacement_lipschitz hb a ha)
    (ea.symm t) (ec.symm s)
  change dist (ea.symm t) (ec.symm s) ≤ (1-(2/3:ℝ))⁻¹ * dist (ea (ea.symm t)) (ea (ec.symm s)) at hbound
  rw [Homeomorph.apply_symm_apply] at hbound
  have hheight := dist_reparametrize_height_le hb c a (ec.symm s)
  change dist (ec (ec.symm s)) (ea (ec.symm s)) ≤ (4/3)*dist c a at hheight
  rw [Homeomorph.apply_symm_apply,dist_comm c a] at hheight
  have htri := (dist_triangle t s (ea (ec.symm s))).trans (add_le_add le_rfl hheight)
  norm_num at hbound
  nlinarith

/-- Joint continuity of the actual inverses holds on the full closed
admissible parameter interval, with a uniform Lipschitz constant. -/
theorem lipschitz_inverse : LipschitzWith 7
    (fun p : {a : ℝ // |a| ≤ b/2} × ℝ => (homeomorph hb p.1.val p.1.property).symm p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := dist_inverse_le hb p.1.val q.1.val p.1.property q.1.property p.2 q.2
  have hfst : dist p.1.val q.1.val ≤ dist p q := le_max_left _ _
  have hsnd : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  change _ ≤ (7:ℝ)*dist p q
  nlinarith

theorem continuous_inverse : Continuous
    (fun p : {a : ℝ // |a| ≤ b/2} × ℝ => (homeomorph hb p.1.val p.1.property).symm p.2) :=
  (lipschitz_inverse hb).continuous

/-- A homeomorphism of the whole parameter cylinder, leaving its first
coordinate fixed and varying the actual scalar diffeomorphism continuously. -/
def fiberHomeomorph : ({a : ℝ // |a| ≤ b/2} × ℝ) ≃ₜ ({a : ℝ // |a| ≤ b/2} × ℝ) where
  toFun p := (p.1,homeomorph hb p.1.val p.1.property p.2)
  invFun p := (p.1,(homeomorph hb p.1.val p.1.property).symm p.2)
  left_inv p := Prod.ext rfl ((homeomorph hb p.1.val p.1.property).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((homeomorph hb p.1.val p.1.property).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk
    ((contDiff_reparametrize hb).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk (continuous_inverse hb)

end ExtendibilityPaper.Geometry.SmoothNormalReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.mollifiedTent_error,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.mollifiedTent_zero_ge,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.cutoff_zero,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiff_cutoff,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.cutoff_eq_zero,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.cutoff_hasCompactSupport,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.lipschitz_cutoff,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiff_reparametrize,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.displacement_lipschitz,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.homeomorph,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiff_homeomorph_symm,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.deriv_reparametrize_ge,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.reparametrize_le_height_iff,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.hasCompactSupport_displacement,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.dist_inverse_le,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.lipschitz_inverse,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.fiberHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
