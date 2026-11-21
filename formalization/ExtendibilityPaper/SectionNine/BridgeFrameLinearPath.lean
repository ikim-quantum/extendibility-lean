import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! Smooth paths of real linear frames in the positive determinant
component. Elementary shears give a path valid at every real time. -/
noncomputable section
open Matrix
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def Reaches (M : Matrix ι ι ℝ) : Prop :=
  ∃ G : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => G t i j)) ∧
    G 0=1 ∧ G 1=M ∧ ∀ t, 0<(G t).det

private theorem reaches_mul {A B : Matrix ι ι ℝ} (hA : Reaches A) (hB : Reaches B) : Reaches (A*B) := by
  obtain ⟨F,hF,hF₀,hF₁,hFd⟩ := hA
  obtain ⟨G,hG,hG₀,hG₁,hGd⟩ := hB
  refine ⟨fun t => F t*G t,fun i j => ?_,by simp [hF₀,hG₀],by simp [hF₁,hG₁],fun t => ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ => (hF i k).mul (hG k j))
  · rw [det_mul]
    exact mul_pos (hFd t) (hGd t)

private theorem reaches_transvection (i j : ι) (hij : i≠j) (c : ℝ) :
    Reaches (Matrix.transvection i j c) := by
  refine ⟨fun t => Matrix.transvection i j (t*c),fun k l => ?_,by simp,by simp,
    fun _ => by rw [det_transvection_of_ne _ _ hij]; norm_num⟩
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> fun_prop

private theorem diag2n_decompose {i j : ι} (hij : i≠j) {c : ℝ} (hc : c≠0) :
    (SpecialLinearGroup.diag2n hij c hc).val=
      Matrix.transvection i j c * Matrix.transvection j i (-c⁻¹) * Matrix.transvection i j c *
      Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1) := by
  ext a b
  by_cases hai : a=i <;> by_cases haj : a=j <;> by_cases hbi : b=i <;> by_cases hbj : b=j
  all_goals try subst a
  all_goals try subst b
  all_goals try contradiction
  all_goals simp_all [SpecialLinearGroup.diag2n_coe,Matrix.diagonal_apply,
    Matrix.one_apply,Matrix.transvection_mul_apply_same,Matrix.mul_transvection_apply_same,
    hij.symm,eq_comm]
  all_goals simp_all [Matrix.transvection,Matrix.one_apply,Matrix.single_apply,eq_comm]
  all_goals field_simp
  all_goals ring

private theorem reaches_SL [Nontrivial ι] (M : SpecialLinearGroup ι ℝ) : Reaches M.val := by
  apply SpecialLinearGroup.diagonal_transvection_induction' (fun X => Reaches X.val) M
  · intro i j hij c hc
    rw [diag2n_decompose hij hc]
    repeat' apply reaches_mul
    all_goals exact reaches_transvection _ _ (by first | exact hij | exact hij.symm) _
  · intro i j hij a
    exact reaches_transvection i j hij a
  · intro A B hA hB
    exact reaches_mul hA hB

private def axialScale (i : ι) (c : ℝ) : Matrix ι ι ℝ := diagonal (fun j => if j=i then c else 1)

private theorem det_axialScale (i : ι) (c : ℝ) : (axialScale i c).det=c := by
  simp [axialScale,det_diagonal]

private theorem reaches_scale (i : ι) {c : ℝ} (hc : 0<c) : Reaches (axialScale i c) := by
  let a (t : ℝ) := 1-Real.smoothTransition t+Real.smoothTransition t*c
  refine ⟨fun t => axialScale i (a t),fun j k => ?_,?_,by simp [a],?_⟩
  · simp only [axialScale,diagonal_apply]
    split_ifs <;> (first | exact contDiff_const | (unfold a; fun_prop))
  · ext j k
    simp [axialScale,a,Matrix.one_apply,diagonal_apply]
  · intro t
    rw [det_axialScale]
    dsimp [a]
    obtain eq|lt := (Real.smoothTransition.nonneg t).eq_or_lt
    · simp [←eq]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (mul_pos lt hc)

/-- Any real matrix with positive determinant has a smooth path from
the identity through positive-determinant matrices. -/
theorem smooth_positive_matrix_path (M : Matrix ι ι ℝ) (hd : 0<M.det) :
    ∃ G : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => G t i j)) ∧
      G 0=1 ∧ G 1=M ∧ ∀ t, 0<(G t).det := by
  classical
  cases subsingleton_or_nontrivial ι with
  | inl h =>
    by_cases hne : Nonempty ι
    · let i := hne.some
      have he : M=axialScale i (M i i) := by
        ext j k
        rw [Subsingleton.elim j i,Subsingleton.elim k i]
        simp [axialScale]
      have hpos : 0<M i i := by
        calc 0<M.det := hd
             _=(axialScale i (M i i)).det := congrArg Matrix.det he
             _=_ := det_axialScale _ _
      exact (congrArg Reaches he).mpr (reaches_scale i hpos)
    · haveI : IsEmpty ι := not_nonempty_iff.mp hne
      exact ⟨fun _ => 1,fun _ _ => contDiff_const,rfl,Subsingleton.elim _ _,fun _ => by simp⟩
  | inr h =>
    let i := Classical.choice (inferInstance : Nonempty ι)
    let D := axialScale i M.det
    let B := axialScale i M.det⁻¹*M
    have hB : B.det=1 := by simp [B,det_mul,det_axialScale,hd.ne']
    have he : D*B=M := by
      rw [show D*B=(D*axialScale i M.det⁻¹)*M from (mul_assoc _ _ _).symm]
      suffices D*axialScale i M.det⁻¹=1 by rw [this,one_mul]
      rw [show D*axialScale i M.det⁻¹=diagonal ((fun j => if j=i then M.det else 1) *
        (fun j => if j=i then M.det⁻¹ else 1)) from diagonal_mul_diagonal _ _]
      ext a b
      by_cases ha : a=i <;> by_cases hab : a=b <;> simp_all [diagonal_apply,Matrix.one_apply,hd.ne']
    exact he ▸ reaches_mul (reaches_scale i hd) (reaches_SL ⟨B,hB⟩)

/-- The same path expressed as invertible operators on the given tangent
space, with smooth dependence of the actual operator on time. -/
theorem smooth_positive_linear_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V ≃L[ℝ] V) (hd : 0<LinearMap.det L.toLinearMap) :
    ∃ F : ℝ → V ≃L[ℝ] V, ContDiff ℝ ∞ (fun t => (F t).toContinuousLinearMap) ∧
      (∀ x, F 0 x=x) ∧ ∀ x, F 1 x=L x := by
  classical
  let b := Module.finBasis ℝ V
  let M := LinearMap.toMatrix b b L.toLinearMap
  obtain ⟨G,hG,hG₀,hG₁,hD⟩ := smooth_positive_matrix_path M (by simpa [M] using hd)
  let Φ := LinearMap.toContinuousLinearMap (((LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=V)
    (F':=V)).toLinearMap).comp (Matrix.toLin b b).toLinearMap)
  have hdG (t : ℝ) : IsUnit (LinearMap.det ((Matrix.toLin b b) (G t))) := by
    rw [LinearMap.det_toLin]
    exact isUnit_iff_ne_zero.mpr (hD t).ne'
  let F (t : ℝ) := (LinearMap.equivOfIsUnitDet (hdG t)).toContinuousLinearEquiv
  have happ (t : ℝ) (x : V) : F t x=((Matrix.toLin b b) (G t)) x :=
    LinearMap.equivOfIsUnitDet_apply (hdG t) x
  have hF (t : ℝ) : (F t).toContinuousLinearMap=Φ (G t) := ContinuousLinearMap.ext (happ t)
  refine ⟨F,?_,?_,?_⟩
  · simp only [hF]
    exact Φ.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hG i j)
  · intro x
    rw [happ,hG₀,Matrix.toLin_one]
    rfl
  · intro x
    rw [happ,hG₁,Matrix.toLin_toMatrix]
    rfl

end ExtendibilityPaper.SectionNine.BridgeFrame
