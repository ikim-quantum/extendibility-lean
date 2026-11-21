import ExtendibilityPaper.SectionEight.SeamCover
import ExtendibilityPaper.SectionEight.SeamHeightCutoff

/-! The radius-r overlap covers every admitted ball, via the Euclidean
mean value theorem on that ball's own lifted sheet. -/
noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints
open Set Topology Filter
open scoped Topology
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace P] [CompactSpace P] {H : AmbientSpinSystem E} {s : Source H P}
  {r R : ℝ} {center : E}

omit [ProperSpace E] in
/-- The Euclidean mean value bound in a lifted ball using its branch-local
physical differentials. -/
theorem ball_height_bound (height : Metric.ball center r → ℝ)
    (model : ∀ x : Metric.ball center r, ∃ (h : E → ℝ) (D : E →L[ℝ] ℝ),
      HasFDerivAt h D x.val ∧ ‖D‖ ≤ 1 ∧ ∀ᶠ z in 𝓝 x, height z = h z.val)
    (x y : Metric.ball center r) : |height y - height x| ≤ dist x.val y.val := by
  classical
  let B := Metric.ball center r
  let F := Function.extend (Subtype.val : B → E) height (fun _ => 0)
  have eq (v : B) : F v.val = height v := Subtype.val_injective.extend_apply _ _ _
  have hd (q : E) (hq : q ∈ B) : ∃ D : E →L[ℝ] ℝ, HasFDerivAt F D q ∧ ‖D‖ ≤ 1 := by
    let z : B := ⟨q,hq⟩
    obtain ⟨h,D,dh,hD,hl⟩ := model z
    refine ⟨D,dh.congr_of_eventuallyEq ?_,hD⟩
    filter_upwards [Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hl] with v hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact (eq w).trans hw
  have diff (q : E) (h : q ∈ B) : DifferentiableAt ℝ F q := (hd q h).choose_spec.1.differentiableAt
  have bound (q : E) (h : q ∈ B) : ‖fderiv ℝ F q‖ ≤ 1 := by
    rw [(hd q h).choose_spec.1.fderiv]
    exact (hd q h).choose_spec.2
  have hh := (convex_ball center r).norm_image_sub_le_of_norm_fderiv_le diff bound x.property y.property
  rw [one_mul,eq y,eq x] at hh
  rwa [dist_comm,dist_eq_norm]

omit [ProperSpace E] [CompactSpace P] in
/-- A pointwise local physical representative with differential of norm
at most one gives the sharp Euclidean estimate on each complete ball lift. -/
theorem BallSection.height_sub_le_dist (b : BallSection s center r) (height : P → ℝ)
    (model : ∀ x ∈ b.patch, ∃ (h : E → ℝ) (D : E →L[ℝ] ℝ),
      HasFDerivAt h D (s.map x) ∧ ‖D‖ ≤ 1 ∧ ∀ᶠ z in 𝓝 x, height z = h (s.map z))
    {x y : P} (hx : x ∈ b.patch) (hy : y ∈ b.patch) :
    height y - height x ≤ dist (s.map x) (s.map y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [b.right_inverse,b.right_inverse]
  apply (le_abs_self _).trans
  apply ball_height_bound (height ∘ b.section) _ x y
  intro q
  obtain ⟨h,D,dh,hD,hl⟩ := model (b.section q) ⟨q,rfl⟩
  refine ⟨h,D,b.right_inverse q ▸ dh,hD,?_⟩
  filter_upwards [b.continuous_section.continuousAt (x := q) hl] with w hw
  exact hw.trans (congrArg h (b.right_inverse w))

/-- The cut at +r is open on the left and the cut at −r is closed on
the right, as for the two truncated extensions in the manuscript. -/
theorem admittedBallsInOnePart_of_physical_height
    (U : Set E) (W : Set P) (height : P → ℝ) (hr : 0 < r)
    (model : ∀ x ∈ W, ∃ (h : E → ℝ) (D : E →L[ℝ] ℝ),
      HasFDerivAt h D (s.map x) ∧ ‖D‖ ≤ 1 ∧ ∀ᶠ z in 𝓝 x,
        SectionEight.saturatedHeight r (height z) = h (s.map z)) :
    AdmittedBallsInOnePart s U R r (W ∩ {x | height x < r}) (W ∩ {x | -r ≤ height x}) := by
  apply admittedBallsInOnePart_of_seamHeight s (SectionEight.saturatedHeight r ∘ height)
  · rintro x ⟨⟨hx,_⟩,hn⟩
    have hh : height x ≤ -r := le_of_not_ge fun h => hn ⟨hx,h⟩
    have H := SectionEight.saturatedHeight_monotone r hh
    simpa [SectionEight.saturatedHeight_middle hr (show abs (-r) ≤ r by rw [abs_neg,abs_of_pos hr])] using H
  · rintro x ⟨⟨hx,_⟩,hn⟩
    have hh : r ≤ height x := le_of_not_gt fun h => hn ⟨hx,h⟩
    have H := SectionEight.saturatedHeight_monotone r hh
    simpa [SectionEight.saturatedHeight_middle hr (abs_of_pos hr).le] using H
  · intro q x hx y hy
    exact q.branch.height_sub_le_dist _ (fun z hz => model z <| (q.patch_subset hz).elim And.left And.left) hx hy
end ExtendibilityPaper.ImmersedConstraints
