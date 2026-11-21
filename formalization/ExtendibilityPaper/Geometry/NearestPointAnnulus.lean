import ExtendibilityPaper.Geometry.NearestPointNormal

/-!
# Lipschitz distance gradients on positive annuli

The residual is nonexpansive on the closed half-reach tube. Normalizing it
away from zero gives a quantitative Lipschitz distance gradient on every
annulus with positive inner radius. These estimates concern the actual
Fréchet derivatives, without assuming differentiability of the projection.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- Normalization is quantitatively Lipschitz away from zero. -/
theorem norm_normalized_sub_le_two_div {v w : E} {a : ℝ}
    (ha : 0 < a) (hv : a ≤ ‖v‖) (hw : a ≤ ‖w‖) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ (2/a) * ‖v-w‖ := by
  have hv0 : 0 < ‖v‖ := ha.trans_le hv
  have hw0 : 0 < ‖w‖ := ha.trans_le hw
  let nv := ‖v‖⁻¹ • v
  let nw := ‖w‖⁻¹ • w
  have hvv : ‖v‖ • nv = v := by simp [nv,hv0.ne']
  have hww : ‖w‖ • nw = w := by simp [nw,hw0.ne']
  have hwn : ‖nw‖ = 1 := by
    simp [nw,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),hw0.ne']
  have he : ‖v‖ • (nv-nw) = (v-w)+(‖w‖-‖v‖) • nw := by
    rw [smul_sub,hvv,sub_smul,hww]
    abel
  have hb := norm_add_le (v-w) ((‖w‖-‖v‖) • nw)
  rw [← he,norm_smul,Real.norm_of_nonneg (norm_nonneg v),norm_smul,
    hwn,mul_one,Real.norm_eq_abs] at hb
  have hr := abs_norm_sub_norm_le w v
  rw [norm_sub_rev w v] at hr
  have hamul := mul_le_mul_of_nonneg_right hv (norm_nonneg (nv-nw))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  change ‖nv-nw‖ * a ≤ 2 * ‖v-w‖
  nlinarith

/-- The normal direction defined by the actual nearest-point residual. -/
def distanceNormal (hS : IsCompact S) (R : ℝ) (x : E) : E :=
  (infDist x S)⁻¹ • (x-extension hS R x)

/-- A closed positive-distance annulus inside the half-reach tube. -/
def distanceAnnulus (S : Set E) (a R : ℝ) : Set E :=
  {x | a ≤ infDist x S ∧ infDist x S ≤ R/2}

omit [InnerProductSpace ℝ E] in
theorem distanceAnnulus_subset_thickening {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    distanceAnnulus S a R ⊆ thickening R S := by
  intro x hx
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · have hpos := ha.trans_le hx.1
      simp only [he,infDist_empty,lt_self_iff_false] at hpos
    · exact hne
  exact (mem_thickening_iff_infDist_lt hne).mpr (hx.2.trans_lt (by linarith))

omit [InnerProductSpace ℝ E] in
theorem norm_residual_eq_infDist (hS : IsCompact S) (R : ℝ) {x : E}
    (hx : x ∈ thickening R S) : ‖x-extension hS R x‖ = infDist x S := by
  rw [extension_of_mem hS hx,← dist_eq_norm]
  exact map_dist hS R ⟨x,hx⟩

theorem norm_distanceNormal (hS : IsCompact S) (R : ℝ) {x : E}
    (hx : x ∈ thickening R S) (hd : 0 < infDist x S) :
    ‖distanceNormal hS R x‖ = 1 := by
  rw [distanceNormal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    norm_residual_eq_infDist hS R hx,inv_mul_cancel₀ hd.ne']

theorem fderiv_infDist_eq_inner_distanceNormal (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist x p = infDist x S)
    {x : E} (hx : x ∈ thickening R S) (hd : 0 < infDist x S) :
    fderiv ℝ (fun z : E => infDist z S) x = innerSL ℝ (distanceNormal hS R x) := by
  rw [(hasFDerivAt_infDist hS R hreach hx hd).fderiv]
  ext v
  simp [distanceNormal,extension_of_mem hS hx]

variable [ProperSpace E]

/-- The actual normal field is Lipschitz on the entire annulus, not merely
on each separate distance level. -/
theorem lipschitzOnWith_distanceNormal (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist x p = infDist x S)
    {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith ⟨2/a,by positivity⟩ (distanceNormal hS R) (distanceAnnulus S a R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxR := distanceAnnulus_subset_thickening hR ha hx
  have hyR := distanceAnnulus_subset_thickening hR ha hy
  have hb := norm_normalized_sub_le_two_div ha
    (hx.1.trans_eq (norm_residual_eq_infDist hS R hxR).symm)
    (hy.1.trans_eq (norm_residual_eq_infDist hS R hyR).symm)
  rw [norm_residual_eq_infDist hS R hxR,norm_residual_eq_infDist hS R hyR] at hb
  change ‖distanceNormal hS R x-distanceNormal hS R y‖ ≤
    (2/a) * ‖(x-extension hS R x)-(y-extension hS R y)‖ at hb
  rw [dist_eq_norm,dist_eq_norm]
  change ‖distanceNormal hS R x-distanceNormal hS R y‖ ≤ (2/a)*‖x-y‖
  exact hb.trans (mul_le_mul_of_nonneg_left
    (residual_extension_norm_le_of_reach hS R hR hreach hxR hyR hx.2 hy.2)
    (by positivity : 0 ≤ 2/a))

/-- The derivative of distance has the same explicit annular Lipschitz
constant, in the operator norm on continuous linear maps. -/
theorem lipschitzOnWith_fderiv_infDist (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist x p = infDist x S)
    {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith ⟨2/a,by positivity⟩
      (fderiv ℝ (fun z : E => infDist z S)) (distanceAnnulus S a R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [fderiv_infDist_eq_inner_distanceNormal hS R hreach
      (distanceAnnulus_subset_thickening hR ha hx) (ha.trans_le hx.1),
    fderiv_infDist_eq_inner_distanceNormal hS R hreach
      (distanceAnnulus_subset_thickening hR ha hy) (ha.trans_le hy.1),
    dist_eq_norm,← map_sub,innerSL_apply_norm]
  simpa only [dist_eq_norm] using (lipschitzOnWith_distanceNormal hS R hR hreach ha).dist_le_mul
    x hx y hy

/-- Squared distance has a two-Lipschitz derivative throughout the closed
half-reach tube, including the original compact set. -/
theorem lipschitzOnWith_fderiv_infDist_sq (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist x p = infDist x S) :
    LipschitzOnWith 2 (fderiv ℝ (fun z : E => infDist z S ^ 2))
      (cthickening (R/2) S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hsub := cthickening_subset_thickening' hR (by linarith : R/2 < R) S
  have hxR := hsub hx
  have hyR := hsub hy
  rw [fderiv_infDist_sq hS R hreach hxR,fderiv_infDist_sq hS R hreach hyR,
    dist_eq_norm,← smul_sub,← map_sub,norm_smul,innerSL_apply_norm]
  rw [← extension_of_mem hS hxR,← extension_of_mem hS hyR]
  have hb := (lipschitzOnWith_residual_of_reach hS R hR hreach).dist_le_mul x hx y hy
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    NNReal.coe_ofNat,NNReal.coe_one,one_mul,dist_eq_norm] at hb ⊢
  linarith

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_normalized_sub_le_two_div,
      ``ExtendibilityPaper.Geometry.NearestPoint.distanceAnnulus_subset_thickening,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_distanceNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_eq_inner_distanceNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_distanceNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_fderiv_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_fderiv_infDist_sq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
