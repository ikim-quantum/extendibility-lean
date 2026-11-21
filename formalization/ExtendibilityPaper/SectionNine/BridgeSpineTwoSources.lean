import ExtendibilityPaper.SectionNine.BridgeSpineWholeComparison
import ExtendibilityPaper.SectionNine.BridgeFrameUntrackedMarks

/-! Compare independent material domains after placing both pairs of ends.
The auxiliary charts determine the source diffeomorphism; only the placed
collars must agree, and no neck data are compared. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']

private def pullback_placement {h : ImmersedRegion d M' N'} {U V : Set M} {U' V' : Set M'}
    {B C : Set (Ambient d)} {δ : ℝ} (Q : TrackedMaterialPath h U' V' B C δ)
    (bd : SmoothBoundary d M N) (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (near : MapsTo E U U') (far : MapsTo E V V') :
    TrackedMaterialPath (materialPullback bd E h) U V B C δ where
  region t := materialPullback bd E (Q.region t)
  first := Q.first
  last := Q.last
  boundary _ := rfl
  smooth := Q.smooth.comp (contMDiff_fst.prodMk (E.contMDiff.comp contMDiff_snd))
  first_smooth := Q.first_smooth
  last_smooth := Q.last_smooth
  start x := Q.start (E x)
  first_start := Q.first_start
  last_start := Q.last_start
  at_first t x hx := Q.at_first t (E x) (near hx)
  at_last t x hx := Q.at_last t (E x) (far hx)
  gap := Q.gap

variable [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M']

theorem matching_placed_ends (hd : 2≤d) (j f h : ImmersedRegion d M N)
    (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2) (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)))
    (B C : Set (Ambient d)) {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈B, ∀ y∈C, δ≤dist x y)
    (round : 0<δ → ∃ c c' : Ambient d, ∃ R T : ℝ, 0<R ∧ 0<T ∧ B=closedBall c R ∧ C=closedBall c' T) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ pair : MatchedPathPair f h
      (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b)
      (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b) B C B C δ,
      ∀ x, pair.alignment x=x := by
  rcases eq_or_lt_of_le hδ with zero|pos
  · subst δ
    have dis : Disjoint (ball u (1/4:ℝ)) (ball v (1/4:ℝ)) := Metric.ball_disjoint_ball (by linarith)
    obtain ⟨b,rb,ba,K,align,first,last⟩ := round_source_matched_comparison hd j f h ij u v hu hv sep
      hr hra ha model same u v (by norm_num) (by norm_num) le_rfl dis (fun _ _ _ _ => dist_nonneg)
    exact ⟨b,rb,ba,{
      left := {K.left with gap := fun _ _ _ _ _ _ => dist_nonneg}
      right := {K.right with gap := fun _ _ _ _ _ _ => dist_nonneg}
      alignment := K.alignment, endpoint := K.endpoint, near_mark := K.near_mark, far_mark := K.far_mark
      near_fill := EqOn.image_eq (fun x _ => first x)
      far_fill := EqOn.image_eq (fun x _ => last x) },align⟩
  · obtain ⟨c,c',R,T,hR,hT,rfl,rfl⟩ := round pos
    have dis : Disjoint (ball c R) (ball c' T) := disjoint_left.mpr (fun x hx hy =>
      (not_le_of_gt pos) (by simpa using gap x (ball_subset_closedBall hx) x (ball_subset_closedBall hy)))
    obtain ⟨b,rb,ba,K,align,_,_⟩ := round_source_matched_comparison hd j f h ij u v hu hv sep
      hr hra ha model same c c' hR hT hδ dis gap
    exact ⟨b,rb,ba,K,align⟩

/-- Independent tracked placements of both bridges may start on different
material domains with different fillings. At positive clearance their common
placed fillings are round. At zero clearance they may be any sets. -/
theorem compare_two_placed_sources (hd : 2≤d) (j f : ImmersedRegion d M N)
    (k h : ImmersedRegion d M' N') (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (model' : range k.map=roundSource u v r)
    {A B A' B' : Set (Ambient d)} {δ : ℝ} (hδ : 0≤δ)
    (P : TrackedMaterialPath f (j.map ⁻¹' closedBall u a) (j.map ⁻¹' closedBall v a) A B δ)
    (Q : TrackedMaterialPath h (k.map ⁻¹' closedBall u a) (k.map ⁻¹' closedBall v a) A' B' δ)
    (left : P.first 1 '' A=Q.first 1 '' A') (right : P.last 1 '' B=Q.last 1 '' B')
    (round : 0<δ → ∃ c c' : Ambient d, ∃ R T : ℝ, 0<R ∧ 0<T ∧
      P.first 1 '' A=closedBall c R ∧ P.last 1 '' B=closedBall c' T)
    (same : ∀ x y, j.map x=k.map y → j.map x∈ball u a ∪ ball v a →
      (P.region 1).map x=(Q.region 1).map y) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, k.map (E x)=j.map x) ∧
      ∃ b : ℝ, r<b ∧ b<a ∧ ∃ path : TrackedMaterialPath f
        (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b) A B δ,
        ∀ x, (path.region 1).map x=h.map (E x) := by
  obtain ⟨E,chart,_⟩ := diffeomorph_of_matching_sheets j k (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => ij.injOn) (fun _ => ik.injOn)
    (fun _ _ => by simpa using model.trans model'.symm)
  let g := materialPullback f.boundary E (Q.region 1)
  have agree : EqOn (P.region 1).map g.map (j.map ⁻¹' (ball u a ∪ ball v a)) :=
    fun x hx => same x (E x) (chart x).symm hx
  obtain ⟨b,rb,ba,K,align⟩ := matching_placed_ends hd j (P.region 1) g ij u v hu hv sep hr hra ha
    model agree _ _ hδ (P.gap 1 ⟨zero_le_one,le_rfl⟩) round
  let U := j.map ⁻¹' closedBall u b
  let V := j.map ⁻¹' closedBall v b
  let L : TrackedMaterialPath f U V A B δ := {P with
    at_first := fun t x hx => P.at_first t x (closedBall_subset_closedBall ba.le hx)
    at_last := fun t x hx => P.at_last t x (closedBall_subset_closedBall ba.le hx) }
  have fits (w : Ambient d) : MapsTo E (j.map ⁻¹' closedBall w b) (k.map ⁻¹' closedBall w a) := by
    intro x hx
    change k.map (E x) ∈ closedBall w a
    rw [chart]
    exact closedBall_subset_closedBall ba.le hx
  let H := pullback_placement Q f.boundary E (fits u) (fits v)
  let joined := K.prepend L H (P.boundary 1) rfl (fun _ => rfl) (fun _ => rfl)
    rfl rfl left.symm right.symm
  obtain ⟨T,finish⟩ := joined.connect
  exact ⟨E,chart,b,rb,ba,T,fun x => (finish x).trans (congrArg (fun y => h.map (E y)) (align x))⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
