import ExtendibilityPaper.SectionNine.BridgeFrameSideDerivative
import ExtendibilityPaper.SectionNine.BridgeFrameHalfspaceGerm

/-! All orientation-preserving linear changes preserving a flat attaching
side occur in smooth paths of side-preserving complete port frames. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def mulEquiv (a : ℝ) (ha : 0<a) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')

private theorem mulEquiv_apply {a : ℝ} (ha : 0<a) (x : ℝ) : mulEquiv a ha x=a*x := by
  change x*a=a*x
  ring

private def shearEquiv (v : V) : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ V)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

private theorem shear_det_pos (v : V) : 0<LinearMap.det (shearEquiv v).toLinearMap := by
  let B := shearEquiv ((1/2:ℝ) • v)
  have h : (shearEquiv v).toLinearMap=B.toLinearMap.comp B.toLinearMap := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (show (shearEquiv v x).1=(B (B x)).1 from rfl) ?_
    change x.2+x.1 • v = (x.2+x.1 • ((1/2:ℝ) • v))+x.1 • ((1/2:ℝ) • v)
    module
  rw [h,LinearMap.det_comp]
  exact mul_self_pos.mpr (by exact B.toLinearEquiv.isUnit_det'.ne_zero)

private theorem tangent_det_pos (L : (ℝ × V) ≃L[ℝ] (ℝ × V)) (hD : 0<LinearMap.det L.toLinearMap)
    (a : ℝ) (ha : 0<a) (B : V ≃L[ℝ] V) (v : V)
    (h : ∀ x : ℝ × V, L x=(a*x.1,B x.2+x.1 • v)) : 0<LinearMap.det B.toLinearMap := by
  let A := mulEquiv a ha
  have hL : L.toLinearMap=(A.toLinearMap.prodMap B.toLinearMap).comp (shearEquiv (B.symm v)).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [show L.toLinearMap x=L x from rfl,h]
    simp [A,mulEquiv_apply,shearEquiv]
  have hA : A.toLinearMap=a • LinearMap.id := by ext x; simp [A,mulEquiv_apply]
  rw [hL,LinearMap.det_comp,LinearMap.det_prodMap,hA,LinearMap.det_smul] at hD
  simp at hD
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hD (shear_det_pos _).le) ha.le

/-- On a flat material collar, the positive determinant of the full
derivative alone suffices, with the normal side fixed by the germ. -/
theorem smooth_side_linear_path {g : ℝ × V → ℝ × V} (L : (ℝ × V) ≃L[ℝ] (ℝ × V))
    (hD : HasFDerivAt g L.toContinuousLinearMap 0) (hg₀ : g 0=0)
    (hside : ∀ᶠ x in 𝓝 0, x.1≤0 → (g x).1≤0) (hdet : 0<LinearMap.det L.toLinearMap) :
    ∃ F : ℝ → (ℝ × V) ≃L[ℝ] (ℝ × V), ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => F z.1 z.2) ∧
      (∀ x, F 0 x=x) ∧ (∀ x, F 1 x=L x) ∧ ∀ t x, (F t x).1≤0 ↔ x.1≤0 := by
  obtain ⟨a,B,v,ha,hform⟩ := derivative_blocks L hD hg₀ hside
  obtain ⟨P,hP,hP₀,hP₁⟩ := smooth_positive_linear_path B (tangent_det_pos L hdet a ha B v hform)
  let m (t : ℝ) := 1-Real.smoothTransition t+Real.smoothTransition t*a
  have hm (t : ℝ) : 0<m t := by
    dsimp [m]
    obtain h|h := (Real.smoothTransition.nonneg t).eq_or_lt
    · simp [←h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (mul_pos h ha)
  let F (t : ℝ) := (mulEquiv (m t) (hm t)).skewProd (P t)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Real.smoothTransition t • v))
  have hf (t : ℝ) (x : ℝ × V) : F t x=(m t*x.1,P t x.2+x.1 • (Real.smoothTransition t • v)) := by
    simp [F,mulEquiv_apply]
  refine ⟨F,?_,fun x => ?_,fun x => ?_,fun t x => ?_⟩
  · simp only [hf]
    have hs : ContDiff ℝ ∞ m := by unfold m; fun_prop
    exact ((hs.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
      (((hP.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd)).add
        ((contDiff_fst.comp contDiff_snd).smul ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)))
  · simp [hf,m,hP₀]
  · simp [hf,m,hP₁,hform]
  · rw [hf]
    change m t*x.1≤0 ↔ x.1≤0
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ (hm t) : m t*x.1≤m t*0 ↔ x.1≤0)

end ExtendibilityPaper.SectionNine.BridgeFrame
