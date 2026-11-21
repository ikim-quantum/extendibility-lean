import ExtendibilityPaper.SectionNine.BridgeFrameShaveAnnulus

/-! Any proper compact attaching footprint on a round angular sphere lies
strictly inside a single enlarged spherical cap. A fixed smooth flat
height at its new edge shaves the old attachment off the annular mark. -/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

def capHeight (c : Ambient d) (r : ℝ) (x : Ambient d) : ℝ :=
  (1/4 : ℝ)*Real.smoothTransition (r^2-‖x-c‖^2)

theorem capHeight_smooth (c : Ambient d) (r : ℝ) : ContDiff ℝ ∞ (capHeight c r) := by
  unfold capHeight
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))

theorem capHeight_pos_iff (c x : Ambient d) {r : ℝ} (hr : 0<r) :
    0<capHeight c r x ↔ x∈ball c r := by
  rw [capHeight,mul_pos_iff_of_pos_left (by norm_num),mem_ball,dist_eq_norm]
  constructor
  · intro h
    have z : 0 < r^2-‖x-c‖^2 := lt_of_not_ge (fun bad => h.ne' (Real.smoothTransition.zero_of_nonpos bad))
    nlinarith [norm_nonneg (x-c)]
  · intro h
    apply Real.smoothTransition.pos_of_pos
    nlinarith [norm_nonneg (x-c)]

theorem capHeight_bounds (c x : Ambient d) (r : ℝ) : 0≤capHeight c r x ∧ capHeight c r x≤1/4 :=
  ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _),
    by unfold capHeight; linarith [Real.smoothTransition.le_one (r^2-‖x-c‖^2)]⟩

theorem cap_shaving (c : Ambient d) {r : ℝ} (hr : 0<r) : Nonempty (AnnularShaving (capHeight c r)) :=
  shave_annular_coordinates _ (capHeight_smooth _ _) (closedBall c r) (isCompact_closedBall _ _)
    (fun x hx => le_antisymm (not_lt.mp (fun h => hx (ball_subset_closedBall ((capHeight_pos_iff c x hr).mp h))))
      (capHeight_bounds c x r).1) (fun _ => capHeight_bounds ..)

/-- The antipode of any omitted point centers a spherical cap strictly
smaller than the whole sphere and strictly containing the given footprint. -/
theorem enlarged_cap {K : Set (RoundBall.Boundary d)} (hc : IsCompact K)
    {p : RoundBall.Boundary d} (hp : p∉K) :
    ∃ r : ℝ, 0<r ∧ r<2 ∧ ∀ x∈K, 0<capHeight (-p.val) r x.val := by
  by_cases hn : K.Nonempty
  · obtain ⟨v,hv,maxim⟩ := hc.exists_isMaxOn hn (continuous_subtype_val.dist continuous_const).continuousOn
    have vn : ‖v.val‖=1 := mem_sphere_zero_iff_norm.mp v.property
    have pn : ‖p.val‖=1 := mem_sphere_zero_iff_norm.mp p.property
    have ne : v.val ≠ p.val := fun h => hp (Subtype.ext h ▸ hv)
    have dpos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have parallelogram := parallelogram_law_with_norm_mul ℝ v.val p.val
    have dr : dist v.val (-p.val)<2 := by
      rw [dist_eq_norm,sub_neg_eq_add]
      rw [vn,pn] at parallelogram
      nlinarith [mul_self_pos.mpr dpos.ne', norm_nonneg (v.val+p.val)]
    obtain ⟨r,hvr,hr⟩ := exists_between dr
    refine ⟨r,dist_nonneg.trans_lt hvr,hr,fun x hx => (capHeight_pos_iff _ _ (dist_nonneg.trans_lt hvr)).mpr ?_⟩
    exact (isMaxOn_iff.mp maxim x hx).trans_lt hvr
  · exact ⟨1,zero_lt_one,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.cap_shaving
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.enlarged_cap
