import Mathlib
import ExtendibilityPaper.Degree.AnalyticSetup

/-!
# Exactness (null-Lagrangian) identity for the degree integrand

For a `C²` coercive map `g : F → F` of a finite-dimensional real normed space and a `C¹`
compactly supported vector field `w : F → F`, we prove
`∫ tr (Dw (g x)) · det (Dg x) dμ = 0`
for every additive Haar measure `μ`.

The proof uses differential forms.  With `vol` the determinant form of a basis, let
`ω y = vol (w y, ·)` be the `(n)`-form obtained by contraction.  Then `dω = tr (Dw) · vol`
(`extDeriv_divForm_eq_trace`), the exterior derivative commutes with pullback
(`extDeriv_pullback`), and the pullback `g^* ω` is a compactly supported `C¹` form, so the
integral of `d (g^* ω)` against the basis vanishes, being a signed sum of integrals of
directional derivatives of compactly supported `C¹` functions (`integral_fderiv_apply_eq_zero`).

* `integral_fderiv_apply_eq_zero` : `∫ D f(x) v dμ = 0` for `f` `C¹` with compact support;
* `extDeriv_divForm_eq_trace` : the divergence/trace identity for the contraction form;
* `integral_trace_fderiv_comp_mul_det_eq_zero` : the exactness identity.
-/

open MeasureTheory Set Metric

namespace ExtendibilityPaper.Degree

section IntegralDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of a directional derivative of a `C¹` compactly supported function vanishes. -/
theorem integral_fderiv_apply_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have hd : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := f) (v := v) (by simp) (by
      simpa using (hd.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)))
    (by simpa using (hf.continuous.integrable_of_hasCompactSupport hc))
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable one_ne_zero _)
  simpa using h

end IntegralDeriv

section Algebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The determinant form of a basis is continuous (finite dimension). -/
lemma continuous_basis_det (b : Module.Basis (Fin (n+1)) ℝ F) : Continuous b.det := by
  have : (b.det : (Fin (n+1) → F) → ℝ) = fun v => Matrix.det (b.toMatrix v) := by
    ext v; exact b.det_apply v
  rw [show (b.det : (Fin (n+1) → F) → ℝ) = _ from this]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hc : Continuous fun x : F => b.repr x i :=
    (b.coord i).continuous_of_finiteDimensional
  exact hc.comp (continuous_apply j)

/-- The determinant form `b.det`, as a continuous alternating map. -/
noncomputable def volCAM (b : Module.Basis (Fin (n+1)) ℝ F) : F [⋀^Fin (n+1)]→L[ℝ] ℝ :=
  { toMultilinearMap := b.det.toMultilinearMap
    cont := continuous_basis_det b
    map_eq_zero_of_eq' := b.det.map_eq_zero_of_eq' }

/-- `volCAM b` is `b.det`. -/
lemma volCAM_apply (b : Module.Basis (Fin (n+1)) ℝ F) (v : Fin (n+1) → F) :
    volCAM b v = b.det v := rfl

omit [FiniteDimensional ℝ F] in
/-- `b.det` of the basis with the `i`-th vector replaced by `x` is the `i`-th coordinate of `x`. -/
lemma det_update_basis (b : Module.Basis (Fin (n+1)) ℝ F) (i : Fin (n+1)) (x : F) :
    b.det (Function.update b i x) = b.repr x i := by
  rw [Module.Basis.det_apply, Module.Basis.toMatrix_update, Module.Basis.toMatrix_self]
  have := congrFun (LinearMap.congr_fun (Matrix.cramer_one (n := Fin (n+1)) (α := ℝ)) (b.repr x)) i
  rw [Matrix.cramer_apply] at this
  simpa using this

/-- Inserting `x` at `i` into `v` with `i`-th entry removed replaces the `i`-th entry by `x`. -/
lemma insertNth_removeNth_update {α : Type*} (v : Fin (n+1) → α) (i : Fin (n+1)) (x : α) :
    Fin.insertNth i x (Fin.removeNth i v) = Function.update v i x := by
  ext j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k; simp [Fin.removeNth]

/-- The alternating sum computing `d (ι_w vol)` on the basis is the trace. -/
lemma sum_vol_cons_eq_trace (b : Module.Basis (Fin (n+1)) ℝ F) (A : F →L[ℝ] F) :
    ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • volCAM b (Matrix.vecCons (A (b i)) (Fin.removeNth i b)) =
      LinearMap.trace ℝ F (A : F →ₗ[ℝ] F) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (volCAM b).map_insertNth i (A (b i)) (Fin.removeNth i b), insertNth_removeNth_update,
    volCAM_apply, det_update_basis]
  simp [Matrix.diag, LinearMap.toMatrix_apply]

/-- The `(n)`-form `ι_w vol`: `y ↦ vol(w y, ·)`. -/
noncomputable def divForm (b : Module.Basis (Fin (n+1)) ℝ F) (w : F → F) :
    F → F [⋀^Fin n]→L[ℝ] ℝ := fun y => (volCAM b).curryLeft (w y)

lemma divForm_apply (b : Module.Basis (Fin (n+1)) ℝ F) (w : F → F) (y : F) (u : Fin n → F) :
    divForm b w y u = volCAM b (Matrix.vecCons (w y) u) :=
  ContinuousAlternatingMap.curryLeft_apply_apply _ _ _

/-- Derivative of the contraction form. -/
lemma hasFDerivAt_divForm (b : Module.Basis (Fin (n+1)) ℝ F) {w : F → F} {y : F} {w' : F →L[ℝ] F}
    (hw : HasFDerivAt w w' y) :
    HasFDerivAt (divForm b w) ((volCAM b).curryLeft ∘L w') y :=
  (volCAM b).curryLeft.hasFDerivAt.comp y hw

/-- Formula for the exterior derivative of the contraction form `ι_w vol`. -/
lemma extDeriv_divForm_apply (b : Module.Basis (Fin (n+1)) ℝ F) {w : F → F} {y : F}
    (hw : DifferentiableAt ℝ w y) (v : Fin (n+1) → F) :
    extDeriv (divForm b w) y v =
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) •
        volCAM b (Matrix.vecCons (fderiv ℝ w y (v i)) (Fin.removeNth i v)) := by
  have hd := hasFDerivAt_divForm b hw.hasFDerivAt
  have hdd : DifferentiableAt ℝ (divForm b w) y := hd.differentiableAt
  rw [extDeriv_apply hdd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_continuousAlternatingMap_apply_const_apply hdd, hd.fderiv]
  simp

/-- `d (ι_w vol) = tr (Dw) · vol` : the exterior derivative of the contraction form evaluated on any tuple. -/
lemma extDeriv_divForm_eq_trace (b : Module.Basis (Fin (n+1)) ℝ F) {w : F → F} {y : F}
    (hw : DifferentiableAt ℝ w y) (u : Fin (n+1) → F) :
    extDeriv (divForm b w) y u = LinearMap.trace ℝ F (fderiv ℝ w y : F →ₗ[ℝ] F) * b.det u := by
  have h := (extDeriv (divForm b w) y).toAlternatingMap.eq_smul_basis_det b
  have h2 := congrArg (fun f => f u) h
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
  rw [show (extDeriv (divForm b w) y) u = (extDeriv (divForm b w) y).toAlternatingMap u from rfl, h2]
  congr 1
  rw [show (extDeriv (divForm b w) y).toAlternatingMap b = extDeriv (divForm b w) y b from rfl,
    extDeriv_divForm_apply b hw, ← sum_vol_cons_eq_trace b]


end Algebra

section Main

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ}

/-- Exactness identity in a fixed basis (`finrank = n + 1`). -/
theorem integral_trace_fderiv_comp_mul_det_eq_zero_aux (μ : Measure F) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin (n+1)) ℝ F) {g : F → F} (hg : ContDiff ℝ 2 g) (hco : Coercive g)
    {w : F → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, LinearMap.trace ℝ F (fderiv ℝ w (g x) : F →ₗ[ℝ] F) *
      LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) ∂μ = 0 := by
  set η : F → F [⋀^Fin n]→L[ℝ] ℝ :=
    fun x => (divForm b w (g x)).compContinuousLinearMap (fderiv ℝ g x) with hη
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  -- the pointwise identity
  have key : ∀ x, extDeriv η x b = LinearMap.trace ℝ F (fderiv ℝ w (g x) : F →ₗ[ℝ] F) *
      LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) := by
    intro x
    have hwd : DifferentiableAt ℝ w (g x) := hw.differentiable one_ne_zero _
    have hω : DifferentiableAt ℝ (divForm b w) (g x) :=
      (hasFDerivAt_divForm b hwd.hasFDerivAt).differentiableAt
    rw [hη, extDeriv_pullback hω hg.contDiffAt (by simp)]
    show extDeriv (divForm b w) (g x) (fderiv ℝ g x ∘ b) = _
    rw [extDeriv_divForm_eq_trace b hwd,
      show (⇑(fderiv ℝ g x) ∘ ⇑b) = ⇑(fderiv ℝ g x : F →ₗ[ℝ] F) ∘ b from rfl,
      Module.Basis.det_comp, Module.Basis.det_self]
    simp
  -- the component functions
  let f : Fin (n+1) → F → ℝ := fun i x => η x (Fin.removeNth i b)
  have hf_eq : ∀ i x, f i x = volCAM b (Matrix.vecCons (w (g x))
      (fun j => fderiv ℝ g x (b (i.succAbove j)))) := by
    intro i x
    simp [f, hη, divForm_apply]
    rfl
  have hf_diff : ∀ i, ContDiff ℝ 1 (f i) := by
    intro i
    have : f i = fun x => (volCAM b).toContinuousMultilinearMap (Matrix.vecCons (w (g x))
      (fun j => fderiv ℝ g x (b (i.succAbove j)))) := funext (hf_eq i)
    rw [this]
    refine (volCAM b).toContinuousMultilinearMap.contDiff.comp (contDiff_pi.2 ?_)
    refine Fin.cases ?_ (fun j => ?_)
    · simp only [Matrix.cons_val_zero]
      exact hw.comp hg1
    · simpa using (hDg.clm_apply contDiff_const)
  have hf_supp : ∀ i, HasCompactSupport (f i) := by
    intro i
    have h1 : HasCompactSupport (fun x => ‖w (g x)‖) :=
      hasCompactSupport_comp hg1.continuous hco hwc.norm
    refine h1.mono ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, norm_eq_zero]
    intro h0
    apply hx
    rw [hf_eq, h0]
    exact (volCAM b).map_coord_zero 0 (by simp)
  have hηd : ∀ x, DifferentiableAt ℝ η x := by
    intro x
    have hω : DifferentiableAt ℝ (divForm b w) (g x) :=
      (hasFDerivAt_divForm b ((hw.differentiable one_ne_zero) (g x)).hasFDerivAt).differentiableAt
    exact (hω.comp x (hg1.differentiable one_ne_zero x)).continuousAlternatingMapCompContinuousLinearMap
      ((hDg.differentiable one_ne_zero) x)
  have hint : ∀ i, Integrable (fun x => fderiv ℝ (f i) x (b i)) μ := fun i =>
    ((((hf_diff i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hf_supp i).fderiv_apply (𝕜 := ℝ) (b i))
  calc ∫ x, LinearMap.trace ℝ F (fderiv ℝ w (g x) : F →ₗ[ℝ] F) *
        LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) ∂μ
      = ∫ x, ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (f i) x (b i) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← key x, extDeriv_apply (hηd x)]
    _ = ∑ i : Fin (n+1), ∫ x, (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (f i) x (b i) ∂μ :=
        integral_finsetSum _ fun i _ => by
          simpa only [zsmul_eq_mul] using (hint i).const_mul (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℝ)
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [zsmul_eq_mul]
        rw [integral_const_mul, integral_fderiv_apply_eq_zero μ (hf_diff i) (hf_supp i), mul_zero]

/-- **Exactness (null-Lagrangian) identity.**  For a `C²` coercive map `g` and a `C¹`
compactly supported vector field `w` on a finite-dimensional real normed space,
`∫ tr (Dw (g x)) · det (Dg x) dμ = 0` for every additive Haar measure `μ`. -/
theorem integral_trace_fderiv_comp_mul_det_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure]
    {g : F → F} (hg : ContDiff ℝ 2 g) (hco : Coercive g)
    {w : F → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, LinearMap.trace ℝ F (fderiv ℝ w (g x) : F →ₗ[ℝ] F) *
      LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) ∂μ = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ F) with h0 | hpos
  · have : Subsingleton F := Module.finrank_zero_iff.1 h0
    have h : ∀ x, LinearMap.trace ℝ F (fderiv ℝ w (g x) : F →ₗ[ℝ] F) = 0 := fun x => by
      rw [show (fderiv ℝ w (g x) : F →ₗ[ℝ] F) = 0 from Subsingleton.elim _ _]; simp
    simp [h]
  · obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ F = n + 1 := ⟨Module.finrank ℝ F - 1, by omega⟩
    exact integral_trace_fderiv_comp_mul_det_eq_zero_aux μ (Module.finBasisOfFinrankEq ℝ F hn)
      hg hco hw hwc

end Main

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.integral_fderiv_apply_eq_zero,
      ``ExtendibilityPaper.Degree.extDeriv_divForm_eq_trace,
      ``ExtendibilityPaper.Degree.integral_trace_fderiv_comp_mul_det_eq_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
