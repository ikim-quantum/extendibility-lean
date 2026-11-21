import ExtendibilityPaper.SectionNine.BridgeSpineWholeComparison
import ExtendibilityPaper.SectionNine.BridgeSpinePlacement

/-! First place the two parametrized collars independently, then compare
the two whole immersions. The collars may overlap at either endpoint. -/
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem whole_comparison_of_collar_placements (hd : 2≤d) (j f h : ImmersedRegion d M N)
    (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2) (model : range j.map=roundSource u v r)
    (P Q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sP : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P z.1 z.2))
    (sQ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => Q z.1 z.2))
    (P₀ : ∀ x, P 0 x=x) (Q₀ : ∀ x, Q 0 x=x)
    (left : EqOn (P 1 ∘ f.map) h.map (j.map ⁻¹' ball u a))
    (right : EqOn (Q 1 ∘ f.map) h.map (j.map ⁻¹' ball v a)) (A B : Set (Ambient d)) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ path : TrackedMaterialPath f (j.map ⁻¹' closedBall u b)
      (j.map ⁻¹' closedBall v b) A B 0, ∀ x, (path.region 1).map x=h.map x := by
  obtain ⟨v₀,F,sv,z₀,z₁,sF,f₀,bF,lF,rF,lEnd,rEnd⟩ :=
    place_both_collars hd j f ij u v hu hv sep hr hra ha model P Q sP sQ P₀ Q₀
  have ends : EqOn (F 1).map h.map (j.map ⁻¹' (ball u a ∪ ball v a)) := by
    rintro x (hx|hx)
    · exact (lEnd (ball_subset_closedBall hx)).trans (left hx)
    · exact (rEnd (ball_subset_closedBall hx)).trans (right hx)
  let X (t : ℝ) := (P (slideTime t)).trans (capTranslation (v₀ (slideTime t)))
  let Y (t : ℝ) := Q (slideTime t)
  obtain ⟨b,rb,ba,T,finish⟩ := round_source_whole_comparison_overlap hd j (F 1) h ij u v hu hv sep hr hra ha
    model ends (X 1 '' A) (Y 1 '' B)
  have st : ContDiff ℝ ∞ slideTime := by unfold slideTime lastJoinClock; fun_prop
  have zero : slideTime 0=0 := by norm_num [slideTime,lastJoinClock,Real.smoothTransition.zero_of_nonpos]
  let placement : TrackedMaterialPath f (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b) A B 0 := {
    region := F, first := X, last := Y, boundary := bF, smooth := sF
    first_smooth := (sP.comp ((st.comp contDiff_fst).prodMk contDiff_snd)).add ((sv.comp st).comp contDiff_fst)
    last_smooth := sQ.comp ((st.comp contDiff_fst).prodMk contDiff_snd)
    start := f₀
    first_start := fun x => by change P (slideTime 0) x+v₀ (slideTime 0)=x; simp [zero,z₀,P₀]
    last_start := fun x => by change Q (slideTime 0) x=x; rw [zero,Q₀]
    at_first := fun t x hx => lF t (closedBall_subset_closedBall ba.le hx)
    at_last := fun t x hx => rF t (closedBall_subset_closedBall ba.le hx)
    gap := fun _ _ _ _ _ _ => dist_nonneg }
  refine ⟨b,rb,ba,placement.append T (bF 1) (fun _ => rfl) rfl rfl,?_⟩
  simpa only [TrackedMaterialPath.append_region_one] using finish

/-- If two separated fillings move to a round pair along prescribed
independent isotopies, their entire disjoint compact tracks can be carried
by one ambient isotopy. The subsequent neck deformation keeps the gap. -/
theorem whole_comparison_of_separated_placements (hd : 2≤d) (j f h : ImmersedRegion d M N)
    (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2) (model : range j.map=roundSource u v r)
    (P Q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sP : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => P z.1 z.2))
    (sQ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => Q z.1 z.2))
    (P₀ : ∀ x, P 0 x=x) (Q₀ : ∀ x, Q 0 x=x)
    (left : EqOn (P 1 ∘ f.map) h.map (j.map ⁻¹' ball u a))
    (right : EqOn (Q 1 ∘ f.map) h.map (j.map ⁻¹' ball v a))
    {A B : Set (Ambient d)} (hA : IsCompact A) (hB : IsCompact B)
    (lA : MapsTo f.map (j.map ⁻¹' ball u a) A) (rB : MapsTo f.map (j.map ⁻¹' ball v a) B)
    (c d' : Ambient d) {R T δ : ℝ} (hR : 0<R) (hT : 0<T) (hδ : 0<δ)
    (toA : P 1 '' A=closedBall c R) (toB : Q 1 '' B=closedBall d' T)
    (gap : ∀ t∈Icc (0:ℝ) 1, ∀ x∈P t '' A, ∀ y∈Q t '' B, δ≤dist x y) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ path : TrackedMaterialPath f (j.map ⁻¹' closedBall u b)
      (j.map ⁻¹' closedBall v b) A B δ, ∀ x, (path.region 1).map x=h.map x := by
  have dis t (ht : t∈Icc (0:ℝ) 1) := disjoint_left.mpr
    (fun x hx hy => (not_le_of_gt hδ) (by simpa using gap t ht x hx x hy))
  obtain ⟨Z,sZ,start,track⟩ := simultaneous_tracking P Q hA hB sP sQ dis
  have eqA t (ht : t∈Icc (0:ℝ) 1) : EqOn (Z t) (P t) A := fun x hx => by simpa [P₀] using (track t ht).1 x hx
  have eqB t (ht : t∈Icc (0:ℝ) 1) : EqOn (Z t) (Q t) B := fun x hx => by simpa [Q₀] using (track t ht).2 x hx
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let g := f.postcompose (Z 1)
  have same : EqOn g.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)) := by
    rintro x (hx|hx)
    · exact (eqA 1 one (lA hx)).trans (left hx)
    · exact (eqB 1 one (rB hx)).trans (right hx)
  have finalDis := dis 1 one
  rw [toA,toB] at finalDis
  obtain ⟨b,rb,ba,path,finish⟩ := round_source_whole_comparison hd j g h ij u v hu hv sep hr hra ha model same
    c d' hR hT hδ.le (finalDis.mono ball_subset_closedBall ball_subset_closedBall)
    (by simpa [toA,toB] using gap 1 one)
  let placement : TrackedMaterialPath f (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b) A B δ := {
    region := fun t => f.postcompose (Z t), first := Z, last := Z
    boundary := fun _ => rfl, smooth := f.contMDiff_postcompose_family Z sZ
    first_smooth := sZ, last_smooth := sZ
    start := fun x => start (f.map x), first_start := start, last_start := start
    at_first := fun _ _ _ => rfl, at_last := fun _ _ _ => rfl
    gap := fun t ht => by rw [(eqA t ht).image_eq,(eqB t ht).image_eq]; exact gap t ht }
  have endA : placement.first 1 '' A = closedBall c R := (eqA 1 one).image_eq.trans toA
  have endB : placement.last 1 '' B = closedBall d' T := (eqB 1 one).image_eq.trans toB
  refine ⟨b,rb,ba,placement.append path rfl (fun _ => rfl) endA endB,fun x => ?_⟩
  rw [TrackedMaterialPath.append_region_one placement path rfl (fun _ => rfl) endA endB]
  exact finish x

end ExtendibilityPaper.SectionNine.BridgeSpine
