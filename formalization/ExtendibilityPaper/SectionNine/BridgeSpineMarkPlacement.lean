import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart
import ExtendibilityPaper.SectionNine.FilledDiskExteriorCollar

/-! Center one round hole while shrinking its neighbor, with the exterior
sphere fixed pointwise. Both coordinate changes are affine on the whole holes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ}

theorem mark_center_distance (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) :
    ‖v‖=1 := by
  have h := dist_triangle u 0 v
  rw [dist_zero_right,dist_zero_left] at h
  linarith

private theorem shifted (u v : Ambient d) (hu : ‖u‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : r<1/2) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, (∀ x∈closedBall u r, A x=x-u) ∧
      EqOn A id (closedBall v r ∪ sphere 0 3) := by
  let H (t : ℝ) := capTranslation ((-t) • u)
  let I := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) :=
    contDiff_snd.add (contDiff_fst.neg.smul contDiff_const)
  obtain ⟨A,_,_,track⟩ := simultaneous_tracking H (fun _ => I) (isCompact_closedBall u r)
    ((isCompact_closedBall v r).union (isCompact_sphere 0 3)) hs contDiff_snd (by
      intro t ht
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      change y=x+(-t) • u at he
      subst y
      have dx : ‖x-u‖≤r := hx
      have nt : ‖(-t) • u‖≤1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
      have nx : ‖x+(-t) • u‖≤r+1 := by
        rw [show x+(-t) • u=(x-u)+(1-t) • u by module]
        have h := norm_add_le (x-u) ((1-t) • u)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
        exact h.trans (add_le_add dx ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hu))
      rcases hy with far|outer
      · have h := dist_triangle u x v
        have h' := dist_triangle x (x+(-t) • u) v
        rw [dist_self_add_right] at h'
        rw [dist_comm u x] at h
        change dist (x+(-t) • u) v≤r at far
        linarith [show dist x u≤r from hx]
      · have h := mem_sphere_zero_iff_norm.mp outer
        linarith)
  have hit := track 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨A 1,fun x hx => ?_,hit.2⟩
  have e := hit.1 x hx
  change A 1 (x+(- (0:ℝ)) • u)=x+(- (1:ℝ)) • u at e
  simpa [sub_eq_add_neg] using e

private theorem shrunken (v : Ambient d) (hv : ‖v‖=1) {r scale : ℝ} (hr : r<1/2) (hl : 0<scale) (hscale : scale≤1) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, (∀ x∈closedBall v r, A x=v+scale • (x-v)) ∧
      EqOn A id (closedBall 0 r ∪ sphere 0 3) := by
  let k (t : ℝ) := 1+Real.smoothTransition t*(scale-1)
  have hk (t : ℝ) : k t∈Icc scale 1 := by
    have g := Real.smoothTransition.nonneg t
    have h := Real.smoothTransition.le_one t
    dsimp [k]; constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos g (sub_nonpos.mpr hscale),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hscale)]
  let iso := LinearIsometryEquiv.refl ℝ (Ambient d)
  let H (t : ℝ) := (capTranslation (-v)).trans (ambientSimilarity v (k t) (hl.trans_le (hk t).1) iso)
  have formula (t : ℝ) (x : Ambient d) : H t x=v+k t • (x-v) := by
    change v+k t • (x+-v)=_; rw [sub_eq_add_neg]
  have sk : ContDiff ℝ ∞ k := contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) := by
    simp only [formula]
    exact contDiff_const.add ((sk.comp contDiff_fst).smul (contDiff_snd.sub contDiff_const))
  let I := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  obtain ⟨A,_,_,track⟩ := simultaneous_tracking H (fun _ => I) (isCompact_closedBall v r)
    ((isCompact_closedBall 0 r).union (isCompact_sphere 0 3)) hs contDiff_snd (by
      intro t _
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      change y=H t x at e
      subst y
      have near : dist (H t x) v ≤ r := by
        rw [formula,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hl.trans_le (hk t).1)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hk t).2).trans hx
      rcases hy with inner|outer
      · have h := dist_triangle v (H t x) 0
        rw [dist_zero_right,hv,dist_comm v] at h
        linarith [show dist (H t x) 0≤r from inner]
      · have h := dist_triangle (H t x) v 0
        simp only [dist_zero_right,hv,mem_sphere_zero_iff_norm.mp outer] at h
        linarith)
  have hit := track 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨A 1,fun x hx => ?_,hit.2⟩
  simpa [formula,k,add_sub_cancel] using hit.1 x hx

theorem center_and_shrink_holes (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r scale : ℝ} (hr : r<1/2) (hl : 0<scale) (hscale : scale≤1) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, (∀ x∈closedBall u r, A x=x-u) ∧
      (∀ x∈closedBall v r, A x=v+scale • (x-v)) ∧ A '' closedBall 0 3=closedBall 0 3 := by
  obtain ⟨J,move,fix⟩ := shifted u v hu sep hr
  obtain ⟨T,shrink,stay⟩ := shrunken v (mark_center_distance u v hu hv sep) hr hl hscale
  let A := J.trans T
  have wall : EqOn A id (sphere 0 3) := fun x hx => (congrArg T (fix (Or.inr hx))).trans (stay (Or.inr hx))
  refine ⟨A,fun x hx => ?_,fun x hx => (congrArg T (fix (Or.inl hx))).trans (shrink x hx),?_⟩
  · change T (J x)=x-u
    rw [move x hx]
    apply stay (Or.inl ?_)
    exact mem_closedBall_zero_iff.mpr hx
  · apply FilledDiskExterior.compact_body_of_round_frontier (by norm_num)
      ((isCompact_closedBall _ _).image A.continuous)
    · change (interior (A.toHomeomorph '' closedBall 0 3)).Nonempty
      rw [← A.toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (3:ℝ)≠0)]
      exact (nonempty_ball.mpr (by norm_num)).image _
    · change frontier (A.toHomeomorph '' closedBall 0 3) ⊆ _
      rw [← A.toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (3:ℝ)≠0)]
      rintro _ ⟨x,hx,rfl⟩
      change A x ∈ _
      simpa only [wall hx, id_eq] using hx
end ExtendibilityPaper.SectionNine.BridgeSpine
