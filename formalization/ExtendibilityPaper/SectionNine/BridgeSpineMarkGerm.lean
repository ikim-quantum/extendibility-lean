import ExtendibilityPaper.SectionNine.BridgeFrameLinearPath
import ExtendibilityPaper.SectionNine.BridgeFrameHalfspaceGerm
import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart

/-! A change of coordinates with a positive derivative at a fixed point can
be realized near that point by a diffeomorphism supported in any prescribed ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ}

theorem localize_mark_germ {v : Ambient d} {g : Ambient d → Ambient d}
    (S : Set (Ambient d)) (hS : IsOpen S) (hv : v∈S) (sg : ContDiffOn ℝ ∞ g S) (fixed : g v=v)
    (oriented : 0 < LinearMap.det (fderiv ℝ g v).toLinearMap) {b : ℝ} (hb : 0<b) :
    ∃ D : Ambient d ≃ₘ[ℝ] Ambient d, ⇑D =ᶠ[𝓝 v] g ∧ ∀ x∉ball v b, D x=x := by
  let h (x : Ambient d) := g (x+v)-v
  let U := (fun x : Ambient d => x+v) ⁻¹' S
  have openU : IsOpen U := hS.preimage (continuous_id.add continuous_const)
  have hsU : ContDiffOn ℝ ∞ h U :=
    (sg.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hx => hx)).sub contDiffOn_const
  have sm := (sg v hv).contDiffAt (hS.mem_nhds hv)
  let V := U ∩ ball 0 b
  have ho : IsOpen V := openU.inter isOpen_ball
  have z : 0∈V := ⟨by simpa [U] using hv,mem_ball_self hb⟩
  let L := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr oriented.ne')).toContinuousLinearEquiv
  have eqL (x) : L x = fderiv ℝ g v x := LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr oriented.ne') x
  have hL : L.toLinearMap = (fderiv ℝ g v).toLinearMap := LinearMap.ext eqL
  obtain ⟨P,sP,p₀,p₁⟩ := smooth_positive_linear_path L (by rwa [hL])
  have e : (P 1).toContinuousLinearMap=fderiv ℝ g v := ContinuousLinearMap.ext (fun x => (p₁ x).trans (eqL x))
  have deriv : HasFDerivAt h (P 1).toContinuousLinearMap 0 := by
    rw [e]
    have tr : HasFDerivAt (fun x : Ambient d => x+v) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id _).add_const _
    have atv : HasFDerivAt g (fderiv ℝ g v) ((0 : Ambient d)+v) := by
      simpa using (sm.differentiableAt (by simp)).hasFDerivAt
    simpa only [h,Function.comp_apply,ContinuousLinearMap.comp_id] using (atv.comp 0 tr).sub_const v
  obtain ⟨r,hr,A,_,_,_,outside,near⟩ := realize_germ_with_linear_path ho z
    (hsU.mono inter_subset_left) (by simp [h,fixed])
    (0 : Ambient d →L[ℝ] ℝ) (by simp) P (sP.comp contDiff_fst |>.clm_apply contDiff_snd)
    p₀ deriv (by simp)
  let D := ((capTranslation (-v)).trans (A 1)).trans (capTranslation v)
  have formula (x) : D x=A 1 (x-v)+v := by change A 1 (x+-v)+v=_; rw [sub_eq_add_neg]
  refine ⟨D,?_,?_⟩
  · filter_upwards [ball_mem_nhds v hr] with x hx
    rw [formula,near _ (show x-v∈closedBall 0 r by simpa [mem_closedBall,dist_eq_norm] using
      (show dist x v≤r from (mem_ball.mp hx).le))]
    simp [h]
  · intro x hx
    rw [formula,outside 1 ⟨zero_le_one,le_rfl⟩ _ (fun hV => hx (by
      simpa [mem_ball,dist_eq_norm] using hV.2)),sub_add_cancel]

end ExtendibilityPaper.SectionNine.BridgeSpine
