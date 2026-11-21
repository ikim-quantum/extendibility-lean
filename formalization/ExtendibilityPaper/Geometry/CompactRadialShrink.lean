import ExtendibilityPaper.Geometry.SmoothRadialDiffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # A smooth radial shrink supported in a fixed ball

The actual global diffeomorphism shrinks the unit ball by a positive factor
at most one and is the identity outside the ball of radius two. Its forward
formula is smooth jointly in the factor and the point, even for arbitrary
real factors. Invertibility is proved for the stated positive range.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.CompactRadialShrink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coefficient (k : ℝ) (v : E) : ℝ :=
  k + (1-k) * Real.smoothTransition (‖v‖^2-1)

def radialMap (k : ℝ) (v : E) : E := coefficient k v • v

@[simp] theorem radialMap_zero (k : ℝ) : radialMap k (0:E)=0 := by
  simp [radialMap]

omit [InnerProductSpace ℝ E] in
theorem coefficient_small (k : ℝ) {v : E} (hv : ‖v‖≤1) :
    coefficient k v=k := by
  have h : ‖v‖^2-1≤0 := by nlinarith [norm_nonneg v]
  simp [coefficient,Real.smoothTransition.zero_of_nonpos h]

theorem radialMap_small (k : ℝ) {v : E} (hv : ‖v‖≤1) :
    radialMap k v=k • v := by
  rw [radialMap,coefficient_small k hv]

omit [InnerProductSpace ℝ E] in
theorem coefficient_large (k : ℝ) {v : E} (hv : 2≤‖v‖) :
    coefficient k v=1 := by
  have h : 1≤‖v‖^2-1 := by nlinarith
  simp [coefficient,Real.smoothTransition.one_of_one_le h]

theorem radialMap_large (k : ℝ) {v : E} (hv : 2≤‖v‖) :
    radialMap k v=v := by
  rw [radialMap,coefficient_large k hv,one_smul]

/-- The displayed formula is smooth jointly for every real parameter. -/
theorem contDiff_radialMap_joint :
    ContDiff ℝ ∞ (fun p : ℝ×E => radialMap p.1 p.2) := by
  exact (contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.norm_sq ℝ).sub contDiff_const)))).smul contDiff_snd

theorem contDiff_radialMap (k : ℝ) : ContDiff ℝ ∞ (radialMap (E:=E) k) :=
  contDiff_radialMap_joint.comp (contDiff_const.prodMk contDiff_id)

private def dilation : E ≃L[ℝ] E where
  toFun v := (2:ℝ) • v
  invFun v := (1/2:ℝ) • v
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv v := by norm_num [smul_smul]
  right_inv v := by norm_num [smul_smul]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {k : ℝ} (hk : 0<k) (hk1 : k≤1)

/-- Conjugation of the proved radial diffeomorphism by dilation by two. -/
def diffeomorph : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ :=
  (dilation (E:=E)).symm.toDiffeomorph.trans
    ((SmoothRadial.diffeomorph hk
      (A:=fun _ : E => 1-k) (fun _ _ => sub_nonneg.mpr hk1)
      (fun _ _ _ => rfl) (fun _ _ => contDiffAt_const)).trans
      (dilation (E:=E)).toDiffeomorph)

@[simp] theorem diffeomorph_apply (v : E) :
    diffeomorph hk hk1 v=radialMap k v := by
  change (2:ℝ) • (SmoothRadial.radialMap k (fun _ : E => 1-k)
    ((1/2:ℝ) • v)) = radialMap k v
  have hn : ‖(1/2:ℝ) • v‖=‖v‖/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    ring
  simp only [SmoothRadial.radialMap,SmoothRadial.coefficient,radialMap,coefficient,
    hn,smul_smul]
  congr 1
  rw [show 4*(‖v‖/2)^2-1=‖v‖^2-1 by ring]
  ring

include hk hk1 in
theorem radialMap_bijective : Function.Bijective (radialMap (E:=E) k) := by
  have h : Function.Bijective (diffeomorph (E:=E) hk hk1) :=
    (diffeomorph (E:=E) hk hk1).bijective
  simpa only [show (diffeomorph (E:=E) hk hk1 : E→E)=radialMap k
    from funext (diffeomorph_apply hk hk1)] using h

include hk hk1 in
/-- The derivative of the actual forward map is invertible everywhere. -/
theorem radialMap_fderiv_bijective (v : E) :
    Function.Bijective (fderiv ℝ (radialMap k) v) := by
  have h := ((diffeomorph (E:=E) hk hk1).mfderivToContinuousLinearEquiv
    (by simp) v).bijective
  change Function.Bijective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (diffeomorph hk hk1) v) at h
  rw [show (diffeomorph (E:=E) hk hk1 : E→E)=radialMap k
    from funext (diffeomorph_apply hk hk1),mfderiv_eq_fderiv] at h
  change Function.Bijective ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (radialMap k v)).symm ∘
    ((fderiv ℝ (radialMap k) v) ∘ (NormedSpace.fromTangentSpace (𝕜:=ℝ) v))) at h
  have h' : Function.Bijective ((fderiv ℝ (radialMap k) v) ∘
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) v)) :=
    h.of_comp_left (NormedSpace.fromTangentSpace (𝕜:=ℝ) (radialMap k v)).symm.injective
  exact (Function.Bijective.of_comp_iff _
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) v).bijective).mp h'

theorem diffeomorph_small {v : E} (hv : ‖v‖≤1) :
    diffeomorph hk hk1 v=k • v := by
  rw [diffeomorph_apply,radialMap_small k hv]

theorem diffeomorph_large {v : E} (hv : 2≤‖v‖) :
    diffeomorph hk hk1 v=v := by
  rw [diffeomorph_apply,radialMap_large k hv]

theorem image_closedBall :
    diffeomorph (E:=E) hk hk1 '' closedBall 0 1 = closedBall 0 k := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv' : ‖v‖≤1 := by simpa using hv
    rw [diffeomorph_small hk hk1 hv']
    simpa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      using mul_le_mul_of_nonneg_left hv' hk.le
  · intro hy
    have hy' : ‖y‖≤k := by simpa using hy
    have hv : ‖k⁻¹ • y‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
      calc k⁻¹*‖y‖ ≤ k⁻¹*k := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hk.le)
           _ = 1 := inv_mul_cancel₀ hk.ne'
    refine ⟨k⁻¹ • y,by simpa using hv,?_⟩
    rw [diffeomorph_small hk hk1 hv,smul_smul,mul_inv_cancel₀ hk.ne',one_smul]

theorem image_ball :
    diffeomorph (E:=E) hk hk1 '' ball 0 1 = ball 0 k := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv' : ‖v‖<1 := by simpa using hv
    rw [diffeomorph_small hk hk1 hv'.le]
    simpa [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      using mul_lt_mul_of_pos_left hv' hk
  · intro hy
    have hy' : ‖y‖<k := by simpa using hy
    have hv : ‖k⁻¹ • y‖<1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
      calc k⁻¹*‖y‖ < k⁻¹*k := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hk)
           _ = 1 := inv_mul_cancel₀ hk.ne'
    refine ⟨k⁻¹ • y,by simpa using hv,?_⟩
    rw [diffeomorph_small hk hk1 hv.le,smul_smul,mul_inv_cancel₀ hk.ne',one_smul]

end ExtendibilityPaper.Geometry.CompactRadialShrink

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.coefficient_small,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.radialMap_small,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.coefficient_large,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.radialMap_large,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.contDiff_radialMap_joint,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.contDiff_radialMap,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.radialMap_bijective,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.radialMap_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.diffeomorph_small,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.diffeomorph_large,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.image_closedBall,
      ``ExtendibilityPaper.Geometry.CompactRadialShrink.image_ball] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
