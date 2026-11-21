import ExtendibilityPaper.Geometry.ConfinedDilationInverseCore
import ExtendibilityPaper.Geometry.SmoothLevelSimilarity
import ExtendibilityPaper.Geometry.SmoothLevelGerm

/-! # Actual scalar-level geometry after a confined dilation

The transformed function uses the genuine compactly supported inverse.
On its core its germ is the globally scaled scalar function. Consequently
the actual level normal, its derivative, and the entire two-sided normal tube
scale exactly whenever the original level lies strictly inside the core.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.ConfinedDilation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (c : E) {A s : ℝ} (hA : 0<A) (hs : 1≤s) (f : E→ℝ)

def levelFunction (z : E) : ℝ := f ((isotopy c hA hs 1).symm z)

@[simp] theorem levelFunction_apply (z : E) :
    levelFunction c hA hs f (isotopy c hA hs 1 z)=f z :=
  congrArg f ((isotopy c hA hs 1).symm_apply_apply z)

theorem contDiff_levelFunction (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (levelFunction c hA hs f) :=
  hf.comp (isotopy c hA hs 1).symm.contMDiff.contDiff

theorem levelFunction_eventuallyEq_scaled {z : E} (hz : dist z c<A) :
    levelFunction c hA hs f =ᶠ[𝓝 (isotopy c hA hs 1 z)]
      SmoothLevel.scaledFunction c s f := by
  filter_upwards [isotopy_one_symm_eventuallyEq_at_core_image c hA hs hz] with y hy
  exact congrArg f hy

theorem normal_levelFunction_apply (hf : Differentiable ℝ f) {z : E}
    (hz : dist z c<A) :
    SmoothLevel.normal (levelFunction c hA hs f) (isotopy c hA hs 1 z)=
      SmoothLevel.normal f z := by
  rw [SmoothLevel.normal_eq_of_eventuallyEq (levelFunction_eventuallyEq_scaled c hA hs f hz)]
  rw [isotopy_one_core c hA hs hz.le]
  exact SmoothLevel.normal_scaledFunction_dilation c s (zero_lt_one.trans_le hs) hf z

theorem regular_levelFunction_apply (hf : Differentiable ℝ f) {z : E}
    (hz : dist z c<A) (hreg : 0<‖fderiv ℝ f z‖) :
    0<‖fderiv ℝ (levelFunction c hA hs f) (isotopy c hA hs 1 z)‖ := by
  rw [(levelFunction_eventuallyEq_scaled c hA hs f hz).fderiv_eq,
    isotopy_one_core c hA hs hz.le]
  exact SmoothLevel.regular_scaledFunction_dilation c s (zero_lt_one.trans_le hs) hf hreg

theorem fderiv_normal_levelFunction_apply (hf : ContDiff ℝ ∞ f) {z : E}
    (hz : dist z c<A) (hreg : 0<‖fderiv ℝ f z‖) :
    fderiv ℝ (SmoothLevel.normal (levelFunction c hA hs f)) (isotopy c hA hs 1 z)=
      s⁻¹ • fderiv ℝ (SmoothLevel.normal f) z := by
  rw [SmoothLevel.fderiv_normal_eq_of_eventuallyEq
    (levelFunction_eventuallyEq_scaled c hA hs f hz),isotopy_one_core c hA hs hz.le]
  exact SmoothLevel.fderiv_normal_scaledFunction_dilation c s (zero_lt_one.trans_le hs) hf hreg

theorem norm_fderiv_normal_levelFunction_apply (hf : ContDiff ℝ ∞ f) {z : E}
    (hz : dist z c<A) (hreg : 0<‖fderiv ℝ f z‖) :
    ‖fderiv ℝ (SmoothLevel.normal (levelFunction c hA hs f)) (isotopy c hA hs 1 z)‖=
      ‖fderiv ℝ (SmoothLevel.normal f) z‖/s := by
  rw [fderiv_normal_levelFunction_apply c hA hs f hf hz hreg,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hs)),div_eq_mul_inv,mul_comm]

/-- The literal level source map uses the actual confined diffeomorphism. -/
def levelEquiv (a : ℝ) : {z:E // f z=a} ≃ {z:E // levelFunction c hA hs f z=a} where
  toFun z := ⟨isotopy c hA hs 1 z, (levelFunction_apply c hA hs f z).trans z.property⟩
  invFun z := ⟨(isotopy c hA hs 1).symm z,z.property⟩
  left_inv z := Subtype.ext ((isotopy c hA hs 1).symm_apply_apply z)
  right_inv z := Subtype.ext ((isotopy c hA hs 1).apply_symm_apply z)

theorem level_normalMap (hf : Differentiable ℝ f) (a : ℝ)
    (hcore : ∀z, f z=a → dist z c<A) (z : {z:E // f z=a}) (t : ℝ) :
    NormalTube.normalMap Subtype.val
      (fun y : {z:E // levelFunction c hA hs f z=a} => SmoothLevel.normal (levelFunction c hA hs f) y.val)
      (levelEquiv c hA hs f a z,s*t)=
    SmoothLevel.dilation c s (zero_lt_one.trans_le hs)
      (NormalTube.normalMap Subtype.val (fun y : {z:E // f z=a} => SmoothLevel.normal f y.val) (z,t)) := by
  change isotopy c hA hs 1 z.val+(s*t) •
    SmoothLevel.normal (levelFunction c hA hs f) (isotopy c hA hs 1 z.val)=_
  rw [normal_levelFunction_apply c hA hs f hf (hcore z z.property),
    isotopy_one_core c hA hs (hcore z z.property).le]
  change c+s • (z.val-c)+(s*t) • SmoothLevel.normal f z.val=
    c+s • (z.val+t • SmoothLevel.normal f z.val-c)
  simp only [smul_sub,smul_add,smul_smul]
  abel

/-- Two-sided tube width scales by the full factor although the ambient
map is fixed outside a larger ball. Only the boundary level needs to be in
the strict affine core. -/
theorem level_normalMap_injOn (hf : Differentiable ℝ f) (a r : ℝ)
    (hcore : ∀z, f z=a → dist z c<A)
    (hinj : InjOn (NormalTube.normalMap Subtype.val
      (fun y : {z:E // f z=a} => SmoothLevel.normal f y.val)) (univ ×ˢ Ioo (-r) r)) :
    InjOn (NormalTube.normalMap Subtype.val
      (fun y : {z:E // levelFunction c hA hs f z=a} => SmoothLevel.normal (levelFunction c hA hs f) y.val))
      (univ ×ˢ Ioo (-(s*r)) (s*r)) := by
  have hs0 : 0<s := zero_lt_one.trans_le hs
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ he
  let e := levelEquiv c hA hs f a
  have ht' : t/s∈Ioo (-r) r := ⟨(lt_div_iff₀ hs0).mpr (by nlinarith [ht.1]),
    (div_lt_iff₀ hs0).mpr (by nlinarith [ht.2])⟩
  have hu' : u/s∈Ioo (-r) r := ⟨(lt_div_iff₀ hs0).mpr (by nlinarith [hu.1]),
    (div_lt_iff₀ hs0).mpr (by nlinarith [hu.2])⟩
  have hl := level_normalMap c hA hs f hf a hcore (e.symm x) (t/s)
  have hr := level_normalMap c hA hs f hf a hcore (e.symm y) (u/s)
  simp only [show levelEquiv c hA hs f a=e from rfl,e.apply_symm_apply,
    mul_div_cancel₀ _ hs0.ne'] at hl hr
  rw [hl,hr] at he
  have hh := hinj ⟨mem_univ _,ht'⟩ ⟨mem_univ _,hu'⟩
    ((SmoothLevel.dilation c s hs0).injective he)
  apply Prod.ext
  · exact e.symm.injective (congrArg Prod.fst hh)
  · exact (div_left_inj' hs0.ne').mp (congrArg Prod.snd hh)

end ExtendibilityPaper.Geometry.ConfinedDilation

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConfinedDilation.levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_levelFunction,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.levelFunction_eventuallyEq_scaled,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.regular_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.fderiv_normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.norm_fderiv_normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.levelEquiv,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.level_normalMap,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.level_normalMap_injOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
