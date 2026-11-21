import ExtendibilityPaper.SectionNine.BridgeFrameOrientation

/-! Simultaneous orientation of two independently parametrized tubes.
The relative derivative from one actual material frame to the other has
the same sign at both ends, before making either chart affine. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {X V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
private theorem product_relative (R A B : X ≃L[ℝ] E) :
    LinearMap.det (R.symm.trans A).toLinearMap * LinearMap.det (R.symm.trans B).toLinearMap =
    LinearMap.det (A.symm.trans B).toLinearMap * LinearMap.det (R.symm.trans A).toLinearMap^2 := by
  have h : (R.symm.trans B).toLinearMap=(A.symm.trans B).toLinearMap.comp (R.symm.trans A).toLinearMap := by
    ext x
    simp
  rw [h,LinearMap.det_comp]; ring

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
private theorem relative_precomp (T : X ≃L[ℝ] X) (A B : X ≃L[ℝ] E) :
    LinearMap.det ((T.trans A).symm.trans B).toLinearMap =
    LinearMap.det (A.symm.trans B).toLinearMap * LinearMap.det T.symm.toLinearMap := by
  have h : ((T.trans A).symm.trans B).toLinearMap=
      (A.symm.trans B).toLinearMap.comp (A.toLinearMap.comp (T.symm.toLinearMap.comp A.symm.toLinearMap)) := by
    ext x; simp
  rw [h,LinearMap.det_comp]
  exact congrArg _ (LinearMap.det_conj T.symm.toLinearMap A.toLinearEquiv)

/-- One transverse isometry makes the two relative tangent maps positive
simultaneously. It preserves all transverse round disks and their radii. -/
theorem orient_raw_tube_pair [Nontrivial V] {g h : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgi : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hhi : ∀ s∈Icc (0:ℝ) 1, (materialFrame h s).IsInvertible)
    (A B C D : (ℝ × V) ≃L[ℝ] E)
    (hA : materialFrame g 0=A.toContinuousLinearMap) (hB : materialFrame g 1=B.toContinuousLinearMap)
    (hC : materialFrame h 0=C.toContinuousLinearMap) (hD : materialFrame h 1=D.toContinuousLinearMap) :
    ∃ R : V ≃ₗᵢ[ℝ] V, let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
      0<LinearMap.det ((T.trans A).symm.trans C).toLinearMap ∧
      0<LinearMap.det ((T.trans B).symm.trans D).toLinearMap := by
  let val (k : ℝ × V → E) (s : ℝ) := LinearMap.det ((materialFrame k s).comp A.symm.toContinuousLinearMap).toLinearMap
  have vc (k : ℝ × V → E) (hk : ContDiff ℝ ∞ k) : Continuous (val k) :=
    ContinuousLinearMap.continuous_det.comp ((smooth_materialFrame hk).continuous.clm_comp continuous_const)
  have vn (k : ℝ × V → E) (hk : ∀ s∈Icc (0:ℝ) 1, (materialFrame k s).IsInvertible)
      (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : val k s≠0 := by
    obtain ⟨J,hJ⟩ := hk s hs
    dsimp only [val]; rw [←hJ]; exact (A.symm.trans J).toLinearEquiv.isUnit_det'.ne_zero
  let p (s : ℝ) := val g s * val h s
  have hc : Continuous p := (vc g hg).mul (vc h hh)
  have hn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : p s≠0 := mul_ne_zero (vn g hgi s hs) (vn h hhi s hs)
  have same : 0<p 0 ↔ 0<p 1 := by
    constructor
    · intro hpos
      by_contra hn'
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨le_of_not_gt hn',hpos.le⟩
      exact hn _ hs he
    · intro hpos
      by_contra hn'
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨le_of_not_gt hn',hpos.le⟩
      exact hn _ hs he
  have sign (s : ℝ) (L J : (ℝ × V) ≃L[ℝ] E) (hl : materialFrame g s=L.toContinuousLinearMap)
      (hj : materialFrame h s=J.toContinuousLinearMap) : 0<p s ↔ 0<LinearMap.det (L.symm.trans J).toLinearMap := by
    simp only [p,val,hl,hj]
    change 0<LinearMap.det (A.symm.trans L).toLinearMap * LinearMap.det (A.symm.trans J).toLinearMap ↔ _
    rw [product_relative,mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (A.symm.trans L).toLinearEquiv.isUnit_det'.ne_zero)]
  have sr := (sign 0 A C hA hC).symm.trans (same.trans (sign 1 B D hB hD))
  by_cases hp : 0<LinearMap.det (A.symm.trans C).toLinearMap
  · exact ⟨LinearIsometryEquiv.refl ℝ V,hp,sr.mp hp⟩
  · obtain ⟨R,hR⟩ := transverse_reflection (V:=V)
    let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
    have ht : LinearMap.det T.toLinearMap=(-1:ℝ) := by
      change LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) R.toLinearMap)=_
      rw [LinearMap.det_prodMap,hR]; simp
    have hti : LinearMap.det T.symm.toLinearMap=(-1:ℝ) := by
      change LinearMap.det T.toLinearEquiv.symm.toLinearMap=_
      rw [LinearEquiv.det_coe_symm,show LinearMap.det T.toLinearEquiv.toLinearMap=(-1:ℝ) from ht]
      norm_num
    have hneg := lt_of_le_of_ne (le_of_not_gt hp) (A.symm.trans C).toLinearEquiv.isUnit_det'.ne_zero
    have hn' := lt_of_le_of_ne (le_of_not_gt (fun hh => hp (sr.mpr hh))) (B.symm.trans D).toLinearEquiv.isUnit_det'.ne_zero
    refine ⟨R,?_⟩
    change 0<LinearMap.det ((T.trans A).symm.trans C).toLinearMap ∧ 0<LinearMap.det ((T.trans B).symm.trans D).toLinearMap
    rw [relative_precomp,relative_precomp,hti]
    constructor <;> linarith

end ExtendibilityPaper.SectionNine.BridgeFrame
