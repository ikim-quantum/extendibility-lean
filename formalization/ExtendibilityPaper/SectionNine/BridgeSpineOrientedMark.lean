import ExtendibilityPaper.SectionNine.BridgeSpinePointMark
import ExtendibilityPaper.SectionNine.BridgeFrameSphereRotation

/-! Extend an arbitrary orientation-preserving sphere marking at one
hole, keeping the other hole fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]

private theorem positive_rotation (R : ℝ → Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (sR : ContDiff ℝ ∞ (fun t => (R t : Ambient d →L[ℝ] Ambient d)))
    (start : ∀ x, R 0 x=x) : 0<LinearMap.det (R 1).toLinearEquiv.toLinearMap := by
  let f (t : ℝ) := LinearMap.det (R t).toLinearEquiv.toLinearMap
  have smooth : Continuous f := ContinuousLinearMap.continuous_det.comp sR.continuous
  have e : (R 0).toLinearEquiv.toLinearMap=LinearMap.id := LinearMap.ext start
  have initial : f 0=1 := by dsimp [f]; rw [e,LinearMap.det_id]
  by_contra bad
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' zero_le_one smooth.continuousOn
    (show 0∈Icc (f 1) (f 0) from ⟨le_of_not_gt bad,by rw [initial]; norm_num⟩)
  exact (R t).toLinearEquiv.isUnit_det'.ne_zero ht

theorem realize_oriented_round_mark (hd : 2≤d) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2) (φ : SphereMark d)
    (oriented : 0<LinearMap.det (fderiv ℝ (radialMark φ) v).toLinearMap) :
    ExtendsRoundMark u v r φ := by
  have nv := mark_center_distance u v hu hv sep
  have nz : v≠0 := norm_pos_iff.mp (by rw [nv]; norm_num)
  obtain ⟨R,sm,start,hit⟩ := smooth_sphere_rotation (E:=Ambient d) (by simpa using hd)
    (radialMark φ v) v (norm_radialMark φ v)
  have sR : ContDiff ℝ ∞ (fun t => (R t : Ambient d →L[ℝ] Ambient d)) :=
    contDiff_clm_apply_iff.mpr (fun x => sm.comp (contDiff_id.prodMk contDiff_const))
  let P (t : ℝ) := R (1-t)
  have sp : ContDiff ℝ ∞ (fun t => (P t : Ambient d →L[ℝ] Ambient d)) :=
    sR.comp (contDiff_const.sub contDiff_id)
  let A := rotation P 0 (1/4) (9/16) sp 1
  have keep (x : Ambient d) : ‖A x‖=‖x‖ := by
    change ‖rotate P 0 (1/4) (9/16) 1 x‖=_
    simpa only [sub_zero] using radius_rotate P 0 (1/4) (9/16) 1 x
  have inner (x : Ambient d) (hx : ‖x‖≤r) : A x=x := by
    have h := rotation_inner P 0 (1/4) (9/16) sp (by norm_num) 1 (x:=x)
      (by rw [sub_zero]; nlinarith [sq_nonneg (‖x‖-r),sq_nonneg (r-1/2),
        mul_self_le_mul_self (norm_nonneg x) (show ‖x‖≤1/2 from hx.trans hl.le)])
    simpa [A,P,start] using h
  have away (x : Ambient d) (hx : 3/4<‖x‖) : A x=R 1 x := by
    change 0+R (1-1*weight (1/4) (9/16) (‖x-0‖^2)) (x-0)=_
    rw [sub_zero,weight_outer (by norm_num) (by nlinarith [sq_nonneg (‖x‖-3/4)])]
    simp
  let C : Ambient d ≃ Ambient d := {
    toFun := radialMark φ, invFun := radialMark φ.symm, left_inv := radialMark_inverse φ,
    right_inv := radialMark_inverse φ.symm }
  let B := C.trans A.toEquiv
  have eq : ⇑B =ᶠ[𝓝 v] ((R 1).toContinuousLinearEquiv.toContinuousLinearMap ∘ radialMark φ) := by
    have g : ∀ᶠ x in 𝓝 v, (3/4 : ℝ)<‖x‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds
      (by change 3/4<‖v‖; rw [nv]; norm_num)
    filter_upwards [g] with x hx
    exact away (radialMark φ x) (by rwa [norm_radialMark])
  apply realize_point_fixed_model u v hu hv sep hr hl φ B
    (fun x => (keep _).trans (norm_radialMark φ x)) _ _ _ (eq.eq_of_nhds.trans hit)
  · let L := (R 1).toContinuousLinearEquiv.toContinuousLinearMap
    have h := L.hasFDerivAt.comp v ((smooth_radialMark φ nz).differentiableAt (by simp)).hasFDerivAt
    rw [(eq.fderiv_eq (𝕜:=ℝ)).trans h.fderiv]
    change 0<LinearMap.det (L.toLinearMap.comp (fderiv ℝ (radialMark φ) v).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (positive_rotation R sR start) oriented
  · intro n
    change A (radialMark φ _)=_
    rw [radialMark_on_sphere _ _ hr,inner]
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp (φ n).property]
  · intro x hx
    exact A.contDiff.contDiffAt.comp x (smooth_radialMark φ hx)
  · intro x hx
    change Injective (fderiv ℝ (A ∘ radialMark φ) x)
    rw [fderiv_comp x (A.contDiff.differentiable (by simp) _) ((smooth_radialMark φ hx).differentiableAt (by simp))]
    have he : (A.mfderivToContinuousLinearEquiv (by simp) (radialMark φ x)).toContinuousLinearMap=
        fderiv ℝ A (radialMark φ x) := by
      change mfderiv (𝓡 d) (𝓡 d) A _=_; rw [mfderiv_eq_fderiv]; rfl
    rw [←he]
    exact (A.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (regular_radialMark φ hx)

variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
  [T2Space M] [T2Space M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']

/-- Round source charts with independently prescribed orientation-preserving
boundary identifications. The sphere maps need not fix any marked point. -/
theorem identify_oriented_round_sources (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (model' : range k.map=roundSource u v r)
    (φ ψ : SphereMark d)
    (left : 0<LinearMap.det (fderiv ℝ (radialMark φ) v).toLinearMap)
    (right : 0<LinearMap.det (fderiv ℝ (radialMark ψ) u).toLinearMap) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞,
      (∀ x (n : RoundBall.Boundary d), j.map x=u+r • n.val → k.map (E x)=u+r • (φ n : Ambient d)) ∧
      (∀ x (n : RoundBall.Boundary d), j.map x=v+r • n.val → k.map (E x)=v+r • (ψ n : Ambient d)) := by
  obtain ⟨G,first,last⟩ := material_marks_of_extensions j ij u v hr model φ ψ
    (realize_oriented_round_mark hd u v hu hv sep hr hl φ left)
    (realize_oriented_round_mark hd v u hv hu (by rwa [dist_comm]) hr hl ψ right)
  obtain ⟨J,coords,_⟩ := diffeomorph_of_matching_sheets j k (fun _ : Unit => univ)
    (fun _ => univ) (fun _ => isClosed_univ) (fun _ => isClosed_univ)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ij.injOn) (fun _ => ik.injOn)
    (fun _ _ => by simpa using model.trans model'.symm)
  exact ⟨G.trans J,fun x n hx => (coords _).trans (first x n hx),fun x n hx => (coords _).trans (last x n hx)⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
