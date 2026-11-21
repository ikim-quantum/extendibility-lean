import ExtendibilityPaper.SectionNine.BridgeFrameRotation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth isometric motion of a marked point on a round inner boundary.
Every concentric sphere and filled ball is invariant throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Submodule
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def reflectNormal (u : E) := (ℝ ∙ u)ᗮ.reflection

private theorem smooth_reflection {u : ℝ → E} (hu : ContDiff ℝ ∞ u) (hne : ∀ t, u t≠0) :
    ContDiff ℝ ∞ (fun z : ℝ × E => reflectNormal (u z.1) z.2) := by
  have he (t : ℝ) (x : E) : reflectNormal (u t) x=
      -((2:ℕ) • (⟪u t,x⟫ / ‖u t‖^2) • u t-x) := by
    simp only [reflectNormal,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    rfl
  simp only [he,two_nsmul]
  have hs := hu.comp (contDiff_fst (𝕜:=ℝ) (F:=E))
  have hnorm : ContDiff ℝ ∞ (fun z : ℝ × E => ‖u z.1‖^2) := hs.norm_sq ℝ
  have hdiv := (hs.inner ℝ contDiff_snd).div hnorm (fun z => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne z.1)))
  exact (((hdiv.smul hs).add (hdiv.smul hs)).sub contDiff_snd).neg

/-- Any two equally distant nonzero marks on concentric shells can be
matched through genuine linear isometries in dimensions at least two.
The moving reflection formula includes antipodal marks. -/
theorem smooth_sphere_rotation (hd : 2≤Module.finrank ℝ E) (x y : E) (hn : ‖x‖=‖y‖) :
    ∃ A : ℝ → E ≃ₗᵢ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ z, A 0 z=z) ∧ A 1 x=y := by
  by_cases he : x=y
  · exact ⟨fun _ => LinearIsometryEquiv.refl ℝ E,contDiff_snd,fun _ => rfl,he⟩
  have hx : x≠0 := by
    intro h
    subst x
    have hy : y=0 := norm_eq_zero.mp (by simpa using hn.symm)
    exact he hy.symm
  let v := x-y
  have hv : v≠0 := sub_ne_zero.mpr he
  have hp : (ℝ ∙ x)ᗮ ≠ ⊥ := by
    intro h
    have q := (ℝ ∙ x).finrank_add_finrank_orthogonal
    rw [h,finrank_bot,finrank_span_singleton hx] at q
    omega
  obtain ⟨a,ha,ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have haw : ⟪a,x⟫=0 := mem_orthogonal_singleton_iff_inner_left.mp ha
  obtain ⟨w,hw,hwa,hwv⟩ : ∃ w : E, w≠0 ∧ ⟪w,x⟫=0 ∧ 0≤⟪w,v⟫ := by
    by_cases hh : 0≤⟪a,v⟫
    · exact ⟨a,ha₀,haw,hh⟩
    · exact ⟨-a,neg_ne_zero.mpr ha₀,by simp [haw],by simpa using (le_of_not_ge hh)⟩
  let u (t : ℝ) := (1-Real.smoothTransition t) • w + Real.smoothTransition t • v
  have hu : ContDiff ℝ ∞ u := ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)
  have hne (t : ℝ) : u t≠0 := by
    intro h
    by_cases hv₁ : Real.smoothTransition t=1
    · exact hv (by simpa [u,hv₁] using h)
    have hlt := (Real.smoothTransition.le_one t).lt_of_ne hv₁
    have h' := congrArg (fun a : E => ⟪w,a⟫) h
    simp only [u,inner_add_right,real_inner_smul_right,inner_zero_right] at h'
    linarith [mul_pos (sub_pos.mpr hlt) (real_inner_self_pos.mpr hw),
      mul_nonneg (Real.smoothTransition.nonneg t) hwv]
  let A (t : ℝ) := (reflectNormal w).trans (reflectNormal (u t))
  have heq : ∀ t z, A t z=reflectNormal (u t) (reflectNormal w z) := fun _ _ => rfl
  refine ⟨A,?_,?_,?_⟩
  · simp only [heq]
    exact (smooth_reflection hu hne).comp (contDiff_fst.prodMk
      ((reflectNormal w).toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  · intro z
    simp [heq,u,reflectNormal]
  · rw [heq]
    have hfix : reflectNormal w x=x := Submodule.reflection_mem_subspace_eq_self
      (mem_orthogonal_singleton_iff_inner_right.mpr hwa)
    rw [hfix]
    simpa [u,reflectNormal,v] using (Submodule.reflection_sub hn)

end ExtendibilityPaper.SectionNine.BridgeFrame
