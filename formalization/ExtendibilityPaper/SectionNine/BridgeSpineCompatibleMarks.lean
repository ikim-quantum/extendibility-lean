import ExtendibilityPaper.SectionNine.BridgeSpineOrientedMark

/-! Identify two round-charted bridge sources for all pairs of boundary
markings with compatible orientation signs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology Submodule
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private def orthogonalMark (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) : SphereMark d := by
  let act (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (n : RoundBall.Boundary d) : RoundBall.Boundary d :=
    ⟨L n.val,mem_sphere_zero_iff_norm.mpr ((L.norm_map _).trans (mem_sphere_zero_iff_norm.mp n.property))⟩
  have smooth (L) : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (act L) := by
    apply contMDiffOn_univ.mp
    apply RoundBall.contMDiffOn_into_sphere d isOpen_univ
    exact (L.toContinuousLinearEquiv.contDiff.contMDiff.comp (RoundBall.contMDiff_boundary_coe d)).contMDiffOn
  exact {
    toFun := act Q
    invFun := act Q.symm
    left_inv := fun n => Subtype.ext (Q.symm_apply_apply n.val)
    right_inv := fun n => Subtype.ext (Q.apply_symm_apply n.val)
    contMDiff_toFun := smooth _
    contMDiff_invFun := smooth _ }

private theorem radial_orthogonal (φ : SphereMark d) (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    radialMark (φ.trans (orthogonalMark Q))=Q ∘ radialMark φ := by
  funext x
  change ‖x‖ • Q (φ (unitDirection x) : Ambient d)=Q (‖x‖ • (φ (unitDirection x) : Ambient d))
  rw [map_smul]

private theorem negative_flip (φ : SphereMark d) (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (neg : LinearMap.det Q.toLinearEquiv.toLinearMap<0) {x : Ambient d} (hx : x≠0)
    (hφ : LinearMap.det (fderiv ℝ (radialMark φ) x).toLinearMap<0) :
    0<LinearMap.det (fderiv ℝ (radialMark (φ.trans (orthogonalMark Q))) x).toLinearMap := by
  let L := Q.toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x ((smooth_radialMark φ hx).differentiableAt (by simp)).hasFDerivAt
  rw [radial_orthogonal]
  change 0<LinearMap.det (fderiv ℝ (L ∘ radialMark φ) x).toLinearMap
  have he : fderiv ℝ (L ∘ radialMark φ) x=L.comp (fderiv ℝ (radialMark φ) x) := h.fderiv
  rw [he]
  change 0 < LinearMap.det (L.toLinearMap.comp (fderiv ℝ (radialMark φ) x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos_of_neg_of_neg neg hφ

private theorem mark_reflection (hd : 2≤d) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) :
    ∃ Q : Ambient d ≃ₗᵢ[ℝ] Ambient d, Q u=u ∧ Q v=v ∧ LinearMap.det Q.toLinearEquiv.toLinearMap<0 := by
  have nv := mark_center_distance u v hu hv sep
  have nu := mark_center_distance v u hv hu (by rwa [dist_comm])
  have p := parallelogram_law_with_norm ℝ u v
  rw [nv,nu] at p
  rw [dist_eq_norm] at sep
  have huv : u+v=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u+v),sq_nonneg (‖u-v‖-2)])
  have hz : u≠0 := norm_pos_iff.mp (by rw [nu]; norm_num)
  have nontrivial : (ℝ ∙ u)ᗮ ≠ ⊥ := by
    intro h
    have q := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [h,finrank_bot,finrank_span_singleton hz] at q
    simp at q; omega
  obtain ⟨a,ha,ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
  let K := (ℝ ∙ a)ᗮ
  have ku : u∈K := mem_orthogonal_singleton_iff_inner_left.mpr (by
    rw [real_inner_comm]; exact mem_orthogonal_singleton_iff_inner_left.mp ha)
  have e := K.reflection_mem_subspace_eq_self ku
  refine ⟨K.reflection,e,?_,?_⟩
  · have eq : v= -u := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact huv
    rw [eq,map_neg,e]
  · change LinearMap.det K.reflection.toLinearMap<0
    rw [K.det_reflection]
    change (-1 : ℝ)^Module.finrank ℝ (ℝ ∙ a)ᗮᗮ < 0
    rw [Submodule.orthogonal_orthogonal,finrank_span_singleton ha₀,pow_one]; norm_num

variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
  [T2Space M] [T2Space M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']

theorem identify_compatibly_marked_round_sources (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (model' : range k.map=roundSource u v r)
    (φ ψ : SphereMark d)
    (orientation : 0 < LinearMap.det (fderiv ℝ (radialMark φ) v).toLinearMap *
      LinearMap.det (fderiv ℝ (radialMark ψ) u).toLinearMap) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞,
      (∀ x (n : RoundBall.Boundary d), j.map x=u+r • n.val → k.map (E x)=u+r • (φ n : Ambient d)) ∧
      (∀ x (n : RoundBall.Boundary d), j.map x=v+r • n.val → k.map (E x)=v+r • (ψ n : Ambient d)) := by
  rcases mul_pos_iff.mp orientation with pos|neg
  · exact identify_oriented_round_sources hd j k ij ik u v hu hv sep hr hl model model' φ ψ pos.1 pos.2
  obtain ⟨Q,qu,qv,sgn⟩ := mark_reflection hd u v hu hv sep
  let k' := k.postcompose Q.toContinuousLinearEquiv.toDiffeomorph
  have fmap (x) : k'.map x=Q (k.map x) := rfl
  have stable (x) : Q x∈roundSource u v r ↔ x∈roundSource u v r := by
    have h (w : Ambient d) (hw : Q w=w) : dist (Q x) w=dist x w := by
      calc
        _ = dist (Q x) (Q w) := by rw [hw]
        _ = _ := Q.dist_map _ _
    change (dist (Q x) 0≤3 ∧ ¬(dist (Q x) u<r ∨ dist (Q x) v<r)) ↔ _
    change _ ↔ (dist x 0≤3 ∧ ¬(dist x u<r ∨ dist x v<r))
    rw [dist_zero_right,dist_zero_right,Q.norm_map,h u qu,h v qv]
  have range' : range k'.map=roundSource u v r := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact (stable _).mpr (model' ▸ mem_range_self x)
    · intro h
      have h' : Q.symm y∈range k.map := model'.symm ▸ (stable _).mp (by simpa using h)
      obtain ⟨x,hx⟩ := h'
      exact ⟨x,(congrArg Q hx).trans (Q.apply_symm_apply y)⟩
  have nv := mark_center_distance u v hu hv sep
  have nu := mark_center_distance v u hv hu (by rwa [dist_comm])
  obtain ⟨E,first,last⟩ := identify_oriented_round_sources hd j k' ij (Q.injective.comp ik) u v hu hv sep
    hr hl model range' (φ.trans (orthogonalMark Q)) (ψ.trans (orthogonalMark Q))
    (negative_flip φ Q sgn (norm_pos_iff.mp (by rw [nv]; norm_num)) neg.1)
    (negative_flip ψ Q sgn (norm_pos_iff.mp (by rw [nu]; norm_num)) neg.2)
  refine ⟨E,?_,?_⟩
  · intro x n hx
    apply Q.injective
    rw [map_add,map_smul,qu]
    exact first x n hx
  · intro x n hx
    apply Q.injective
    rw [map_add,map_smul,qv]
    exact last x n hx
end ExtendibilityPaper.SectionNine.BridgeSpine
