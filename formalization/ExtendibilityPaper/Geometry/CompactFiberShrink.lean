import ExtendibilityPaper.Geometry.CompactRadialShrink

/-!
# A smooth compactly supported shrink on horizontal fibers

The vertical coordinate is preserved. A smooth cutoff selects a positive
horizontal shrink factor near the central fiber and turns it off outside
the prescribed vertical strip. The inverse is obtained from the actual
bijective map and its invertible derivative.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.CompactFiberShrink

/-- Equal to one near the central fiber and zero outside the vertical strip. -/
def cutoff (b t : ℝ) : ℝ := 1-Real.smoothTransition (4*t^2/b^2-1)

theorem cutoff_nonneg (b t : ℝ) : 0 ≤ cutoff b t := by
  unfold cutoff
  linarith [Real.smoothTransition.le_one (4*t^2/b^2-1)]

theorem cutoff_le_one (b t : ℝ) : cutoff b t ≤ 1 := by
  unfold cutoff
  linarith [Real.smoothTransition.nonneg (4*t^2/b^2-1)]

theorem cutoff_small {b t : ℝ} (hb : 0<b) (ht : |t|≤b/2) : cutoff b t=1 := by
  have ht2 : t^2≤(b/2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t) (by positivity : 0≤b/2)).mpr ht
  have he : 4*t^2/b^2-1≤0 := by
    have hratio : 4*t^2/b^2≤1 := (div_le_one (sq_pos_of_pos hb)).mpr (by nlinarith)
    linarith
  simp only [cutoff,Real.smoothTransition.zero_of_nonpos he,sub_zero]

theorem cutoff_large {b t : ℝ} (hb : 0<b) (ht : b≤|t|) : cutoff b t=0 := by
  have ht2 : b^2≤t^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hb.le (abs_nonneg t)).mpr ht
  have he : 1≤4*t^2/b^2-1 := by
    have hratio : 2≤4*t^2/b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by nlinarith)
    linarith
  simp only [cutoff,Real.smoothTransition.one_of_one_le he,sub_self]

@[simp] theorem cutoff_zero (b : ℝ) : cutoff b 0=1 := by
  norm_num [cutoff,Real.smoothTransition.zero_of_nonpos]

theorem contDiff_cutoff (b : ℝ) : ContDiff ℝ ∞ (cutoff b) := by
  unfold cutoff
  apply contDiff_const.sub
  apply Real.smoothTransition.contDiff.comp
  fun_prop

/-- The horizontal shrink factor remains in the interval `[k,1]`. -/
def factor (k b t : ℝ) : ℝ := 1-(1-k)*cutoff b t

theorem le_factor {k : ℝ} (hk1 : k≤1) (b t : ℝ) : k≤factor k b t := by
  have h := mul_le_mul_of_nonneg_left (cutoff_le_one b t) (sub_nonneg.mpr hk1)
  unfold factor
  nlinarith

theorem factor_le_one {k : ℝ} (hk1 : k≤1) (b t : ℝ) : factor k b t≤1 := by
  have h := mul_nonneg (sub_nonneg.mpr hk1) (cutoff_nonneg b t)
  unfold factor
  linarith

theorem factor_pos {k : ℝ} (hk : 0<k) (hk1 : k≤1) (b t : ℝ) : 0<factor k b t :=
  hk.trans_le (le_factor hk1 b t)

theorem factor_small (k : ℝ) {b t : ℝ} (hb : 0<b) (ht : |t|≤b/2) :
    factor k b t=k := by simp [factor,cutoff_small hb ht]

theorem factor_large (k : ℝ) {b t : ℝ} (hb : 0<b) (ht : b≤|t|) :
    factor k b t=1 := by simp [factor,cutoff_large hb ht]

@[simp] theorem factor_zero (k b : ℝ) : factor k b 0=k := by simp [factor]

theorem contDiff_factor (k b : ℝ) : ContDiff ℝ ∞ (factor k b) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_cutoff b))

theorem contDiff_factor_joint (b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => factor p.1 b p.2) :=
  contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_cutoff b).comp contDiff_snd))

section FiberDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth map preserving the last coordinate has an invertible block
derivative whenever its actual derivatives on horizontal fibers are invertible. -/
private theorem fiber_fderiv_bijective (f : E×ℝ → E)
    (hf : ContDiff ℝ ∞ f)
    (hderiv : ∀ t x, Function.Bijective (fderiv ℝ (fun y => f (y,t)) x))
    (p : E×ℝ) : Function.Bijective (fderiv ℝ (fun z => (f z,z.2)) p) := by
  let D := fderiv ℝ (fun z : E×ℝ => (f z,z.2)) p
  have hD : HasFDerivAt (fun z : E×ℝ => (f z,z.2)) D p :=
    ((hf.prodMk contDiff_snd).differentiable (by simp) p).hasFDerivAt
  have hsnd : (ContinuousLinearMap.snd ℝ E ℝ).comp D = ContinuousLinearMap.snd ℝ E ℝ :=
    hD.snd.unique hasFDerivAt_snd
  have hfiber : HasFDerivAt (fun y : E => f (y,p.2))
      (((ContinuousLinearMap.fst ℝ E ℝ).comp D).comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 :=
    hD.fst.comp p.1 (hasFDerivAt_prodMk_left (𝕜:=ℝ) p.1 p.2)
  have he : ((ContinuousLinearMap.fst ℝ E ℝ).comp D).comp (ContinuousLinearMap.inl ℝ E ℝ) =
      fderiv ℝ (fun y => f (y,p.2)) p.1 := hfiber.fderiv.symm
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D v=0 at hv
    have hv2 : v.2=0 := by
      have h := congrArg (fun A : (E×ℝ) →L[ℝ] ℝ => A v) hsnd
      simpa [hv] using h.symm
    have hv1 : v.1=0 := by
      apply (hderiv p.2 p.1).injective
      rw [map_zero,← he]
      have h := congrArg Prod.fst hv
      simpa [← hv2] using h
    exact Prod.ext hv1 hv2
  exact ⟨hi,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hi⟩

end FiberDerivative

section Map
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual horizontal radial shrink, with the vertical coordinate fixed. -/
def fiberMap (k b : ℝ) (p : E×ℝ) : E×ℝ :=
  (CompactRadialShrink.radialMap (factor k b p.2) p.1,p.2)

@[simp] theorem fiberMap_snd (k b : ℝ) (p : E×ℝ) : (fiberMap k b p).2=p.2 := rfl

/-- The formula is smooth jointly in the shrink parameter and both coordinates. -/
theorem contDiff_fiberMap_joint (b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×(E×ℝ) => fiberMap p.1 b p.2) := by
  have hfactor : ContDiff ℝ ∞ (fun p : ℝ×(E×ℝ) => factor p.1 b p.2.2) :=
    (contDiff_factor_joint b).comp (contDiff_fst.prodMk contDiff_snd.snd)
  exact (CompactRadialShrink.contDiff_radialMap_joint.comp
    (hfactor.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd

theorem contDiff_fiberMap (k b : ℝ) : ContDiff ℝ ∞ (fiberMap (E:=E) k b) :=
  (contDiff_fiberMap_joint b).comp (contDiff_const.prodMk contDiff_id)

@[simp] theorem fiberMap_one (b : ℝ) (p : E×ℝ) : fiberMap 1 b p=p := by
  simp [fiberMap,factor,CompactRadialShrink.radialMap,CompactRadialShrink.coefficient]

theorem fiberMap_large_horizontal (k b : ℝ) {p : E×ℝ} (hp : 2≤‖p.1‖) :
    fiberMap k b p=p := by
  rw [fiberMap,CompactRadialShrink.radialMap_large _ hp]

theorem fiberMap_large_vertical (k : ℝ) {b : ℝ} (hb : 0<b) {p : E×ℝ} (hp : b≤|p.2|) :
    fiberMap k b p=p := by
  simp [fiberMap,factor_large k hb hp,CompactRadialShrink.radialMap,
    CompactRadialShrink.coefficient]

theorem fiberMap_small (k : ℝ) {b : ℝ} (hb : 0<b) {p : E×ℝ}
    (hv : ‖p.1‖≤1) (ht : |p.2|≤b/2) : fiberMap k b p=(k • p.1,p.2) := by
  rw [fiberMap,factor_small k hb ht,CompactRadialShrink.radialMap_small k hv]

theorem fiberMap_central (k b : ℝ) {v : E} (hv : ‖v‖≤1) :
    fiberMap k b (v,0)=(k • v,0) := by
  simp only [fiberMap,factor_zero,CompactRadialShrink.radialMap_small k hv]

/-- The same fixed compact cylinder contains every nonidentity point. -/
theorem fiberMap_eq_of_not_mem (k : ℝ) {b : ℝ} (hb : 0<b) {p : E×ℝ}
    (hp : p ∉ closedBall (0:E) 2 ×ˢ Icc (-b) b) : fiberMap k b p=p := by
  by_cases hv : 2≤‖p.1‖
  · exact fiberMap_large_horizontal k b hv
  by_cases ht : b≤|p.2|
  · exact fiberMap_large_vertical k hb ht
  exfalso
  apply hp
  refine ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge hv),?_⟩
  exact abs_le.mp (le_of_not_ge ht)

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {k : ℝ} (hk : 0<k) (hk1 : k≤1) (b : ℝ)

include hk hk1 in
theorem fiberMap_bijective : Function.Bijective (fiberMap (E:=E) k b) := by
  constructor
  · rintro ⟨v,t⟩ ⟨w,u⟩ he
    have ht : t=u := congrArg Prod.snd he
    subst u
    have hv : v=w := (CompactRadialShrink.radialMap_bijective
      (factor_pos hk hk1 b t) (factor_le_one hk1 b t)).injective (congrArg Prod.fst he)
    exact Prod.ext hv rfl
  · rintro ⟨v,t⟩
    obtain ⟨w,hw⟩ := (CompactRadialShrink.radialMap_bijective
      (factor_pos hk hk1 b t) (factor_le_one hk1 b t)).surjective v
    exact ⟨(w,t),Prod.ext hw rfl⟩

include hk hk1 in
/-- The actual joint derivative is invertible; no parameter-inverse assumption is used. -/
theorem fiberMap_fderiv_bijective (p : E×ℝ) :
    Function.Bijective (fderiv ℝ (fiberMap k b) p) := by
  apply fiber_fderiv_bijective (fun z => CompactRadialShrink.radialMap (factor k b z.2) z.1)
    (contDiff_fiberMap k b).fst
  intro t v
  exact CompactRadialShrink.radialMap_fderiv_bijective
    (factor_pos hk hk1 b t) (factor_le_one hk1 b t) v

private def derivativeEquiv (p : E×ℝ) : (E×ℝ) ≃L[ℝ] (E×ℝ) :=
  (LinearEquiv.ofBijective (fderiv ℝ (fiberMap k b) p).toLinearMap
    (fiberMap_fderiv_bijective hk hk1 b p)).toContinuousLinearEquivOfContinuous
      (fderiv ℝ (fiberMap k b) p).continuous

private def homeomorph : (E×ℝ) ≃ₜ (E×ℝ) :=
  (Equiv.ofBijective (fiberMap k b) (fiberMap_bijective hk hk1 b)).toHomeomorphOfContinuousOpen
    (contDiff_fiberMap k b).continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (f' := derivativeEquiv hk hk1 b)
      (fun p => (contDiff_fiberMap k b).contDiffAt.hasStrictFDerivAt'
        ((contDiff_fiberMap k b).differentiable (by simp) p).hasFDerivAt (by simp)))

private theorem contDiff_homeomorph_symm :
    ContDiff ℝ ∞ (homeomorph (E:=E) hk hk1 b).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := homeomorph (E:=E) hk hk1 b
  let D := derivativeEquiv hk hk1 b (e.symm y)
  apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (by trivial)
  · exact ((contDiff_fiberMap k b).differentiable (by simp) (e.symm y)).hasFDerivAt
  · exact (contDiff_fiberMap k b).contDiffAt

/-- The genuine global smooth diffeomorphism with the displayed fiber formula. -/
def diffeomorph : Diffeomorph 𝓘(ℝ,E×ℝ) 𝓘(ℝ,E×ℝ) (E×ℝ) (E×ℝ) ∞ where
  toEquiv := (homeomorph hk hk1 b).toEquiv
  contMDiff_toFun := (contDiff_fiberMap k b).contMDiff
  contMDiff_invFun := (contDiff_homeomorph_symm hk hk1 b).contMDiff

@[simp] theorem diffeomorph_apply (p : E×ℝ) : diffeomorph hk hk1 b p=fiberMap k b p := rfl

@[simp] theorem diffeomorph_snd (p : E×ℝ) : (diffeomorph hk hk1 b p).2=p.2 := rfl

theorem diffeomorph_large_horizontal {p : E×ℝ} (hp : 2≤‖p.1‖) :
    diffeomorph hk hk1 b p=p := fiberMap_large_horizontal k b hp

theorem diffeomorph_large_vertical (hb : 0<b) {p : E×ℝ} (hp : b≤|p.2|) :
    diffeomorph hk hk1 b p=p := fiberMap_large_vertical k hb hp

theorem diffeomorph_eq_of_not_mem (hb : 0<b) {p : E×ℝ}
    (hp : p ∉ closedBall (0:E) 2 ×ˢ Icc (-b) b) : diffeomorph hk hk1 b p=p :=
  fiberMap_eq_of_not_mem k hb hp

theorem diffeomorph_central {v : E} (hv : ‖v‖≤1) :
    diffeomorph hk hk1 b (v,0)=(k • v,0) := fiberMap_central k b hv

/-- The central closed disk is exactly the closed disk of radius `k`. -/
theorem image_closedDisk :
    diffeomorph (E:=E) hk hk1 b '' (closedBall (0:E) 1 ×ˢ ({0}:Set ℝ)) =
      closedBall (0:E) k ×ˢ ({0}:Set ℝ) := by
  ext p
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    have ht0 : t=0 := ht
    subst t
    rw [diffeomorph_apply,fiberMap_central k b (mem_closedBall_zero_iff.mp hv)]
    refine ⟨?_,rfl⟩
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hk.le
  · rintro ⟨hv,ht⟩
    have ht0 : p.2=0 := ht
    have hv0 : ‖k⁻¹ • p.1‖≤1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
      have h := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) (inv_nonneg.mpr hk.le)
      simpa only [inv_mul_cancel₀ hk.ne'] using h
    refine ⟨(k⁻¹ • p.1,0),⟨mem_closedBall_zero_iff.mpr hv0,rfl⟩,?_⟩
    rw [diffeomorph_apply,fiberMap_central k b hv0,smul_inv_smul₀ hk.ne']
    exact Prod.ext rfl ht0.symm

end Map
end ExtendibilityPaper.Geometry.CompactFiberShrink

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff_nonneg,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff_le_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff_small,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff_large,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.cutoff_zero,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.contDiff_cutoff,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.le_factor,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor_le_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor_pos,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor_small,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor_large,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.factor_zero,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.contDiff_factor,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.contDiff_factor_joint,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_snd,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.contDiff_fiberMap_joint,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.contDiff_fiberMap,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_large_horizontal,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_large_vertical,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_small,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_central,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_eq_of_not_mem,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_bijective,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.fiberMap_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_snd,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_large_horizontal,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_large_vertical,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_eq_of_not_mem,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.diffeomorph_central,
      ``ExtendibilityPaper.Geometry.CompactFiberShrink.image_closedDisk] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
