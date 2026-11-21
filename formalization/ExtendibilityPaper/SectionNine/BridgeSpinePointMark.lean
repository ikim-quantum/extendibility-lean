import ExtendibilityPaper.SectionNine.BridgeSpineMarkedSource
import ExtendibilityPaper.SectionNine.BridgeSpineMarkGerm

/-! Extension of a point-fixing, positively oriented marking. Its derivative
and all higher order behavior at the fixed point are free. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private theorem fixed_membership {e : Ambient d ≃ₘ[ℝ] Ambient d} {S : Set (Ambient d)}
    (fix : ∀ x∈S, e x=x) (x) : e.symm x∈S ↔ x∈S := by
  constructor
  · intro h
    have eq : x=e.symm x := (e.apply_symm_apply x).symm.trans (fix _ h)
    rwa [eq]
  · intro h
    have eq : e.symm x=x := e.injective ((e.apply_symm_apply x).trans (fix _ h).symm)
    rwa [eq]

theorem realize_point_fixed_model (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (φ : SphereMark d)
    (B : Ambient d ≃ Ambient d) (normB : ∀ x, ‖B x‖=‖x‖)
    (action : ∀ n : RoundBall.Boundary d, B (r • n.val)=r • (φ n : Ambient d))
    (sB : ∀ x ≠ 0, ContDiffAt ℝ ∞ B x) (reg : ∀ x ≠ 0, Injective (fderiv ℝ B x))
    (point : B v=v) (oriented : 0<LinearMap.det (fderiv ℝ B v).toLinearMap) :
    ExtendsRoundMark u v r φ := by
  have nv := mark_center_distance u v hu hv sep
  have nz : v≠0 := norm_pos_iff.mp (by rw [nv]; norm_num)
  obtain ⟨D,near,supp⟩ := localize_mark_germ ({0} : Set (Ambient d))ᶜ
    isClosed_singleton.isOpen_compl nz (fun x hx => (sB x hx).contDiffWithinAt)
    point oriented (by norm_num : (0:ℝ)<1/4)
  have low (x : Ambient d) (hx : ‖x‖≤r) : D x=x := by
    apply supp
    intro hit
    have h := dist_triangle v x 0
    rw [dist_zero_right,nv,dist_comm v,dist_zero_right] at h
    linarith [mem_ball.mp hit]
  have high (x : Ambient d) (hx : 3<‖x‖) : D x=x := by
    apply supp
    intro hit
    have h := dist_triangle x v 0
    rw [dist_zero_right,dist_zero_right,nv] at h
    linarith [mem_ball.mp hit]
  let T := B.trans D.toEquiv.symm
  have near' : ⇑T =ᶠ[𝓝 v] id := by
    filter_upwards [near] with x hx
    change D.symm (B x)=x
    rw [←hx,D.symm_apply_apply]
  apply realize_corrected_round_mark u v hu hv sep hr hl φ T near'
  · intro x
    have h := fixed_membership (S:={y : Ambient d | ‖y‖<r}) (fun y hy => low y (LT.lt.le hy)) (B x)
    exact h.trans (by change ‖B x‖<r ↔ _; rw [normB])
  · intro x
    have h := fixed_membership (S:={y : Ambient d | 3<‖y‖}) high (B x)
    change (3<‖T x‖) ↔ 3<‖B x‖ at h
    simpa only [not_lt,normB] using not_congr h
  · intro n
    change D.symm (B _)=_
    rw [action]
    apply D.injective
    change D (D.symm (r • (φ n : Ambient d)))=D (r • (φ n : Ambient d))
    rw [D.apply_symm_apply,low]
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp (φ n).property]
  · intro x hx
    exact D.symm.contDiff.contDiffAt.comp x (sB x hx)
  · intro x hx
    change Injective (fderiv ℝ (D.symm ∘ B) x)
    rw [fderiv_comp x (D.symm.contDiff.differentiable (by simp) _) ((sB x hx).differentiableAt (by simp))]
    have hd : (D.symm.mfderivToContinuousLinearEquiv (by simp) (B x)).toContinuousLinearMap=
        fderiv ℝ D.symm (B x) := by
      change mfderiv (𝓡 d) (𝓡 d) D.symm _=_; rw [mfderiv_eq_fderiv]; rfl
    rw [←hd]
    exact (D.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (reg x hx)

theorem realize_point_fixed_round_mark (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (φ : SphereMark d)
    (point : φ (unitDirection v)=unitDirection v)
    (oriented : 0<LinearMap.det (fderiv ℝ (radialMark φ) v).toLinearMap) :
    ExtendsRoundMark u v r φ := by
  let B : Ambient d ≃ Ambient d := {
    toFun := radialMark φ, invFun := radialMark φ.symm, left_inv := radialMark_inverse φ,
    right_inv := radialMark_inverse φ.symm }
  exact realize_point_fixed_model u v hu hv sep hr hl φ B (norm_radialMark φ)
    (fun n => radialMark_on_sphere φ n hr) (fun _ hx => smooth_radialMark φ hx)
    (fun _ hx => regular_radialMark φ hx) (by change radialMark φ v=v; rw [radialMark,point,radial_unitDirection]) oriented

end ExtendibilityPaper.SectionNine.BridgeSpine
