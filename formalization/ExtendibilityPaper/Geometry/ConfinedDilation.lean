import ExtendibilityPaper.Geometry.CompactRadialShrink
import ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # A genuine dilation confined to a fixed larger ball

The inverse of an explicit radial shrink is exactly dilation on a core ball.
All times fix the exterior of one larger ball. Both forward and inverse maps
are jointly smooth. These are ambient maps for the manuscript's relative
scaling argument; tameness of an arbitrary transformed region is not claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.ConfinedDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Physical coordinates on a ball with center c and positive radius B. -/
def frame (c : E) (B : ℝ) (hB : 0 < B) : E ≃ₘ[ℝ] E where
  toFun x := c + B • x
  invFun x := B⁻¹ • (x-c)
  left_inv x := by simp [hB.ne']
  right_inv x := by simp [hB.ne']
  contMDiff_toFun := (contDiff_const.add (contDiff_const.smul contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_const.smul (contDiff_id.sub contDiff_const)).contMDiff

@[simp] theorem frame_apply (c : E) (B : ℝ) (hB : 0 < B) (x : E) :
    frame c B hB x = c+B • x := rfl

@[simp] theorem frame_symm_apply (c : E) (B : ℝ) (hB : 0 < B) (x : E) :
    (frame c B hB).symm x = B⁻¹ • (x-c) := rfl

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def shrink (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    E ≃ₘ[ℝ] E :=
  (frame c B hB).symm.trans ((CompactRadialShrink.diffeomorph hk hk1).trans (frame c B hB))

theorem shrink_apply (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) (x : E) :
    shrink c B hB hk hk1 x =
      c+B • CompactRadialShrink.radialMap k (B⁻¹ • (x-c)) := by
  simp [shrink]

theorem shrink_core (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) {x : E} (hx : dist x c ≤ B) :
    shrink c B hB hk hk1 x = c+k • (x-c) := by
  have hn : ‖B⁻¹ • (x-c)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    calc B⁻¹ * ‖x-c‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using hx) (inv_nonneg.mpr hB.le)
         _ = 1 := inv_mul_cancel₀ hB.ne'
  rw [shrink_apply,CompactRadialShrink.radialMap_small k hn]
  congr 1
  simp only [smul_smul]
  congr 1
  field_simp

theorem shrink_exterior (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) {x : E} (hx : 2*B ≤ dist x c) :
    shrink c B hB hk hk1 x = x := by
  have hn : 2 ≤ ‖B⁻¹ • (x-c)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    calc 2 = B⁻¹ * (2*B) := by field_simp
         _ ≤ B⁻¹ * ‖x-c‖ := mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using hx) (inv_nonneg.mpr hB.le)
  rw [shrink_apply,CompactRadialShrink.radialMap_large k hn]
  simp [hB.ne']

theorem shrink_symm_core (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) {x : E} (hx : dist x c ≤ k*B) :
    (shrink c B hB hk hk1).symm x = c+k⁻¹ • (x-c) := by
  apply (shrink c B hB hk hk1).injective
  change shrink c B hB hk hk1 ((shrink c B hB hk hk1).symm x) =
    shrink c B hB hk hk1 (c+k⁻¹ • (x-c))
  rw [Diffeomorph.apply_symm_apply]
  have hy : dist (c+k⁻¹ • (x-c)) c ≤ B := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    calc k⁻¹ * ‖x-c‖ ≤ k⁻¹ * (k*B) :=
          mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hx) (inv_nonneg.mpr hk.le)
         _ = B := inv_mul_cancel_left₀ hk.ne' B
  rw [shrink_core c B hB hk hk1 hy]
  simp [hk.ne']

theorem shrink_symm_exterior (c : E) (B : ℝ) (hB : 0 < B) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) {x : E} (hx : 2*B ≤ dist x c) :
    (shrink c B hB hk hk1).symm x = x := by
  apply (shrink c B hB hk hk1).injective
  change shrink c B hB hk hk1 ((shrink c B hB hk hk1).symm x) = shrink c B hB hk hk1 x
  rw [Diffeomorph.apply_symm_apply,shrink_exterior c B hB hk hk1 hx]

open CompactFiberShrinkIsotopy

variable (c : E) {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)

private theorem scale_pos (hs : 1 ≤ s) : 0 < s := zero_lt_one.trans_le hs
private theorem inv_scale_le_one (hs : 1 ≤ s) : s⁻¹ ≤ 1 := (inv_le_one₀ (scale_pos hs)).mpr hs

/-- One compactly supported isotopy, with support radius 2*s*R independent of time. -/
def isotopy (u : ℝ) : E ≃ₘ[ℝ] E :=
  (shrink c (s*R) (mul_pos (scale_pos hs) hR)
    (factor_pos (inv_pos.mpr (scale_pos hs)) (inv_scale_le_one hs) u)
    (factor_le_one (inv_scale_le_one hs) u)).symm

/-- The expanding factor ranges from one to s, smoothly in time. -/
def expansion (s u : ℝ) : ℝ := (factor s⁻¹ u)⁻¹

theorem isotopy_core (u : ℝ) {x : E} (hx : dist x c ≤ R) :
    isotopy c hR hs u x = c+expansion s u • (x-c) := by
  apply shrink_symm_core
  have hfac := le_factor (inv_scale_le_one hs) u
  have hBR : R = s⁻¹ * (s*R) := (inv_mul_cancel_left₀ (scale_pos hs).ne' R).symm
  exact hx.trans (hBR.trans_le (mul_le_mul_of_nonneg_right hfac
    (mul_nonneg (scale_pos hs).le hR.le)))

theorem isotopy_exterior (u : ℝ) {x : E} (hx : 2*(s*R) ≤ dist x c) :
    isotopy c hR hs u x = x := shrink_symm_exterior _ _ _ _ _ hx

theorem isotopy_symm_exterior (u : ℝ) {x : E} (hx : 2*(s*R) ≤ dist x c) :
    (isotopy c hR hs u).symm x = x := by
  change shrink c (s*R) (mul_pos (scale_pos hs) hR)
    (factor_pos (inv_pos.mpr (scale_pos hs)) (inv_scale_le_one hs) u)
    (factor_le_one (inv_scale_le_one hs) u) x = x
  exact shrink_exterior _ _ _ _ _ hx

theorem isotopy_symm_apply (u : ℝ) (x : E) :
    (isotopy c hR hs u).symm x = c+(s*R) •
      CompactRadialShrink.radialMap (factor s⁻¹ u) ((s*R)⁻¹ • (x-c)) := by
  change shrink c (s*R) (mul_pos (scale_pos hs) hR)
    (factor_pos (inv_pos.mpr (scale_pos hs)) (inv_scale_le_one hs) u)
    (factor_le_one (inv_scale_le_one hs) u) x = _
  exact shrink_apply _ _ _ _ _ x

theorem contDiff_isotopy_symm :
    ContDiff ℝ ∞ (fun p : ℝ×E => (isotopy c hR hs p.1).symm p.2) := by
  have hrad : ContDiff ℝ ∞ (fun p : ℝ×E =>
      CompactRadialShrink.radialMap (factor s⁻¹ p.1) ((s*R)⁻¹ • (p.2-c))) :=
    CompactRadialShrink.contDiff_radialMap_joint.comp
    (((contDiff_factor s⁻¹).comp contDiff_fst).prodMk
      (contDiff_const.smul (contDiff_snd.sub contDiff_const)))
  have hh : ContDiff ℝ ∞ (fun p : ℝ×E => c+(s*R) •
      CompactRadialShrink.radialMap (factor s⁻¹ p.1) ((s*R)⁻¹ • (p.2-c))) :=
    contDiff_const.add (contDiff_const.smul hrad)
  have heq : (fun p : ℝ×E => (isotopy c hR hs p.1).symm p.2) =
      (fun p : ℝ×E => c+(s*R) • CompactRadialShrink.radialMap
        (factor s⁻¹ p.1) ((s*R)⁻¹ • (p.2-c))) :=
    funext (fun p => isotopy_symm_apply c hR hs p.1 p.2)
  rw [heq]
  exact hh

theorem contDiff_isotopy : ContDiff ℝ ∞ (fun p : ℝ×E => isotopy c hR hs p.1 p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family
    (fun u => (isotopy c hR hs u).symm) (contDiff_isotopy_symm c hR hs)

@[simp] theorem isotopy_zero (x : E) : isotopy c hR hs 0 x = x := by
  apply (isotopy c hR hs 0).symm.injective
  change (isotopy c hR hs 0).symm (isotopy c hR hs 0 x) = (isotopy c hR hs 0).symm x
  rw [Diffeomorph.symm_apply_apply]
  rw [isotopy_symm_apply,factor_zero]
  simp only [CompactRadialShrink.radialMap,CompactRadialShrink.coefficient,sub_self,
    zero_mul,add_zero,one_smul]
  rw [smul_smul,mul_inv_cancel₀ (mul_pos (scale_pos hs) hR).ne',one_smul]
  abel

theorem isotopy_one_core {x : E} (hx : dist x c ≤ R) :
    isotopy c hR hs 1 x = c+s • (x-c) := by
  rw [isotopy_core c hR hs 1 hx]
  simp [expansion]

end ExtendibilityPaper.Geometry.ConfinedDilation

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_symm_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_symm_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_symm_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_isotopy_symm,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_zero,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_core] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
