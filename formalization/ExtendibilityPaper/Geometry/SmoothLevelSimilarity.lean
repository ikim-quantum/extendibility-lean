import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import ExtendibilityPaper.Geometry.NormalTubeMetric
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Literal scalar levels and their normalized-gradient tubes under positive
centered dilation. Normals and their derivatives are computed from the scaled
function, rather than supplied as geometric certificates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def dilation (c : E) (s : ℝ) (hs : 0<s) : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ where
  toFun z := c+s • (z-c)
  invFun z := c+s⁻¹ • (z-c)
  left_inv z := by simp [hs.ne']
  right_inv z := by simp [hs.ne']
  contMDiff_toFun := (contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))).contMDiff
  contMDiff_invFun := (contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))).contMDiff

def scaledFunction (c : E) (s : ℝ) (f : E→ℝ) (z : E) : ℝ := f (c+s⁻¹ • (z-c))

omit [CompleteSpace E] in
@[simp] theorem scaledFunction_dilation (c : E) (s : ℝ) (hs : 0<s) (f : E→ℝ) (z : E) :
    scaledFunction c s f (dilation c s hs z)=f z := by
  change f ((dilation c s hs).symm (dilation c s hs z))=f z
  rw [Diffeomorph.symm_apply_apply]

omit [CompleteSpace E] in
theorem contDiff_scaledFunction (c : E) (s : ℝ) {f : E→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scaledFunction c s f) :=
  hf.comp (contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const)))

omit [CompleteSpace E] in
theorem fderiv_scaledFunction (c : E) (s : ℝ) {f : E→ℝ} (hf : Differentiable ℝ f) (z : E) :
    fderiv ℝ (scaledFunction c s f) z=s⁻¹ • fderiv ℝ f (c+s⁻¹ • (z-c)) := by
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c).const_smul s⁻¹ |>.const_add c
  have hh := (hf (c+s⁻¹ • (z-c))).hasFDerivAt.comp z hi
  change HasFDerivAt (scaledFunction c s f)
    ((fderiv ℝ f (c+s⁻¹ • (z-c))).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) z at hh
  rw [hh.fderiv]
  ext v
  simp

theorem scalarGradient_scaledFunction (c : E) (s : ℝ) {f : E→ℝ} (hf : Differentiable ℝ f) (z : E) :
    scalarGradient (scaledFunction c s f) z=s⁻¹ • scalarGradient f (c+s⁻¹ • (z-c)) := by
  simp only [scalarGradient,fderiv_scaledFunction c s hf,map_smul]

theorem normal_scaledFunction (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : Differentiable ℝ f) (z : E) :
    normal (scaledFunction c s f) z=normal f (c+s⁻¹ • (z-c)) := by
  rw [normal,scalarGradient_scaledFunction c s hf,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs),mul_inv_rev,smul_smul]
  rw [inv_inv,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  rfl

theorem normal_scaledFunction_dilation (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : Differentiable ℝ f) (z : E) :
    normal (scaledFunction c s f) (dilation c s hs z)=normal f z := by
  rw [normal_scaledFunction c s hs hf]
  change normal f ((dilation c s hs).symm (dilation c s hs z))=normal f z
  rw [Diffeomorph.symm_apply_apply]

omit [CompleteSpace E] in
theorem regular_scaledFunction_dilation (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : Differentiable ℝ f) {z : E} (hz : 0<‖fderiv ℝ f z‖) :
    0<‖fderiv ℝ (scaledFunction c s f) (dilation c s hs z)‖ := by
  rw [fderiv_scaledFunction c s hf]
  change 0<‖s⁻¹ • fderiv ℝ f ((dilation c s hs).symm (dilation c s hs z))‖
  rw [Diffeomorph.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact mul_pos (inv_pos.mpr hs) hz

theorem fderiv_normal_scaledFunction_dilation (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : ContDiff ℝ ∞ f) {z : E} (hz : 0<‖fderiv ℝ f z‖) :
    fderiv ℝ (normal (scaledFunction c s f)) (dilation c s hs z)=s⁻¹ • fderiv ℝ (normal f) z := by
  have he : normal (scaledFunction c s f)=(fun x => normal f (c+s⁻¹ • (x-c))) :=
    funext (normal_scaledFunction c s hs (hf.differentiable (by simp)))
  rw [he]
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) (dilation c s hs z)).sub_const c).const_smul s⁻¹ |>.const_add c
  have hn := ((contDiffAt_normal hf hz).differentiableAt (by simp)).hasFDerivAt
  have hinv : c+s⁻¹ • (dilation c s hs z-c)=z := (dilation c s hs).symm_apply_apply z
  have hn' : HasFDerivAt (normal f) (fderiv ℝ (normal f) z)
      (c+s⁻¹ • (dilation c s hs z-c)) := by simpa only [hinv] using hn
  have hh := hn'.comp (dilation c s hs z) hi
  change HasFDerivAt (fun x => normal f (c+s⁻¹ • (x-c)))
    ((fderiv ℝ (normal f) z).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) (dilation c s hs z) at hh
  rw [hh.fderiv]
  ext v
  simp

theorem norm_fderiv_normal_scaledFunction_dilation (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : ContDiff ℝ ∞ f) {z : E} (hz : 0<‖fderiv ℝ f z‖) :
    ‖fderiv ℝ (normal (scaledFunction c s f)) (dilation c s hs z)‖=
      ‖fderiv ℝ (normal f) z‖/s := by
  rw [fderiv_normal_scaledFunction_dilation c s hs hf hz,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs),div_eq_mul_inv,mul_comm]

/-- The actual level subtypes are identified by centered dilation. -/
def scaledLevelEquiv (c : E) (s : ℝ) (hs : 0<s) (f : E→ℝ) (a : ℝ) :
    {z:E // f z=a} ≃ {z:E // scaledFunction c s f z=a} where
  toFun z := ⟨dilation c s hs z,by rw [scaledFunction_dilation]; exact z.property⟩
  invFun z := ⟨(dilation c s hs).symm z,z.property⟩
  left_inv z := Subtype.ext ((dilation c s hs).symm_apply_apply z)
  right_inv z := Subtype.ext ((dilation c s hs).apply_symm_apply z)

/-- Exact conjugacy of the literal level normal tube, including depth. -/
theorem scaledLevel_normalMap (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : Differentiable ℝ f) (a : ℝ) (z : {z:E // f z=a}) (t : ℝ) :
    NormalTube.normalMap Subtype.val (fun y : {z:E // scaledFunction c s f z=a} =>
      normal (scaledFunction c s f) y.val) (scaledLevelEquiv c s hs f a z,s*t)=
    dilation c s hs (NormalTube.normalMap Subtype.val (fun y : {z:E // f z=a} => normal f y.val) (z,t)) := by
  change dilation c s hs z.val+(s*t) • normal (scaledFunction c s f) (dilation c s hs z.val)=_
  rw [normal_scaledFunction_dilation c s hs hf]
  change c+s • (z.val-c)+(s*t) • normal f z.val=c+s • (z.val+t • normal f z.val-c)
  simp only [smul_sub,smul_add,smul_smul]
  abel

theorem scaledLevel_normalMap_injOn (c : E) (s : ℝ) (hs : 0<s) {f : E→ℝ}
    (hf : Differentiable ℝ f) (a r : ℝ)
    (hinj : InjOn (NormalTube.normalMap Subtype.val (fun y : {z:E // f z=a} => normal f y.val))
      (univ ×ˢ Ioo (-r) r)) :
    InjOn (NormalTube.normalMap Subtype.val (fun y : {z:E // scaledFunction c s f z=a} =>
      normal (scaledFunction c s f) y.val)) (univ ×ˢ Ioo (-(s*r)) (s*r)) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ he
  let e := scaledLevelEquiv c s hs f a
  have ht' : t/s∈Ioo (-r) r := ⟨(lt_div_iff₀ hs).mpr (by nlinarith [ht.1]),
    (div_lt_iff₀ hs).mpr (by nlinarith [ht.2])⟩
  have hu' : u/s∈Ioo (-r) r := ⟨(lt_div_iff₀ hs).mpr (by nlinarith [hu.1]),
    (div_lt_iff₀ hs).mpr (by nlinarith [hu.2])⟩
  have he' := he
  have hleft := scaledLevel_normalMap c s hs hf a (e.symm x) (t/s)
  have hright := scaledLevel_normalMap c s hs hf a (e.symm y) (u/s)
  simp only [show scaledLevelEquiv c s hs f a=e from rfl,e.apply_symm_apply,
    mul_div_cancel₀ _ hs.ne'] at hleft hright
  rw [hleft,hright] at he'
  have hh := hinj ⟨mem_univ _,ht'⟩ ⟨mem_univ _,hu'⟩ ((dilation c s hs).injective he')
  apply Prod.ext
  · exact e.symm.injective (congrArg Prod.fst hh)
  · exact (div_left_inj' hs.ne').mp (congrArg Prod.snd hh)

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_scaledFunction,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_scaledFunction,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regular_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.norm_fderiv_normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevelEquiv,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevel_normalMap,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevel_normalMap_injOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
