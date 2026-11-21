import ExtendibilityPaper.SectionNine.BridgeSpineNeckComparison
import ExtendibilityPaper.SectionNine.BridgeFrameTrackedPair
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialChart
import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart

/-! Glue the two regular neck motions to the same marked collar regions.
At terminal time equality on the two collars and on the neck gives
equality of the physical maps everywhere on the material source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : Set (Ambient d)} {shift : ℝ → Ambient d} {δ w : ℝ}

private theorem lift_one_neck (f : ImmersedRegion d M N) {g : ℝ × V → Ambient d}
    (P : NeckMotion g shift A B δ w) (ss : ContDiff ℝ ∞ shift) (start : shift 0=0)
    (C : HandleCharts (d:=d) M V) (U W : Set M) (uL : U⊆C.left) (wR : W⊆C.right)
    (coords : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤w)
    (near : ∀ x∈C.left∩C.neck, (C.chart x).1≤w)
    (far : ∀ x∈C.right∩C.neck, 1-w≤(C.chart x).1)
    (eq : EqOn (g ∘ C.chart) f.map C.neck) :
    ∃ Q : TrackedMaterialPath f U W A B δ,
      (∀ x, Q.first 1 x=x+shift 1) ∧ (∀ x, Q.last 1 x=P.distal 1 x) ∧
      EqOn (Q.region 1).map (fun x => f.map x+shift 1) C.left ∧
      EqOn (Q.region 1).map (P.distal 1 ∘ f.map) C.right ∧
      EqOn (Q.region 1).map (P.neck 1 ∘ C.chart) C.neck := by
  let H (t : ℝ) := capTranslation (shift t)
  have sH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) := contDiff_snd.add (ss.comp contDiff_fst)
  obtain ⟨q,bq,sq,l,r,n⟩ := glue_chart_motion f C P.neck P.smooth
    (fun t _ x hx => P.regular t _ (coords x hx).1 _ (coords x hx).2) H P.distal sH P.distal_smooth
    (fun t _ x hx => by
      change P.neck t (C.chart x)=f.map x+shift t
      rw [←eq hx.2]; exact P.left t _ ⟨(coords x hx.2).1.1,near x hx⟩ _ (coords x hx.2).2)
    (fun t _ x hx => by
      rw [←eq hx.2]; exact P.right t _ ⟨far x hx,(coords x hx.2).1.2⟩ _ (coords x hx.2).2)
  let Q : TrackedMaterialPath f U W A B δ := {
    region := q, first := fun t => H (Real.smoothTransition t), last := fun t => P.distal (Real.smoothTransition t)
    boundary := bq, smooth := sq
    first_smooth := sH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    last_smooth := P.distal_smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    start := fun x => by
      rcases C.cover x with h|h|h
      · rw [l 0 x h]; change f.map x+shift (Real.smoothTransition 0)=_; simp [start]
      · simpa only [Real.smoothTransition.zero,P.distal_start] using r 0 x h
      · exact (n 0 x h).trans (by simpa only [Real.smoothTransition.zero,P.start,comp_apply] using eq h)
    first_start := fun x => by change x+shift (Real.smoothTransition 0)=x; simp [start]
    last_start := fun x => by simp [P.distal_start]
    at_first := fun t x hx => l t x (uL hx)
    at_last := fun t x hx => r t x (wR hx)
    gap := by rintro t _ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact P.gap _ x hx y hy }
  refine ⟨Q,fun x => by change x+shift (Real.smoothTransition 1)=_; simp,
    fun x => by change P.distal (Real.smoothTransition 1) x=_; simp,?_,?_,?_⟩
  · intro x hx; change (q 1).map x=H 1 (f.map x); simpa only [Real.smoothTransition.one] using l 1 x hx
  · intro x hx; change (q 1).map x=P.distal 1 (f.map x); simpa only [Real.smoothTransition.one] using r 1 x hx
  · intro x hx; change (q 1).map x=P.neck 1 (C.chart x); simpa only [Real.smoothTransition.one] using n 1 x hx

theorem glue_matching_necks (f h : ImmersedRegion d M N) {g k : ℝ × V → Ambient d}
    (P : NeckMotion g shift A B δ w) (Q : NeckMotion k shift A B δ w)
    (ss : ContDiff ℝ ∞ shift) (start : shift 0=0)
    (endN : P.neck 1=Q.neck 1) (endR : ∀ x, P.distal 1 x=Q.distal 1 x)
    (C : HandleCharts (d:=d) M V) (U W : Set M) (uL : U⊆C.left) (wR : W⊆C.right)
    (coords : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤w)
    (near : ∀ x∈C.left∩C.neck, (C.chart x).1≤w)
    (far : ∀ x∈C.right∩C.neck, 1-w≤(C.chart x).1)
    (eg : EqOn (g ∘ C.chart) f.map C.neck) (ek : EqOn (k ∘ C.chart) h.map C.neck)
    (agree : EqOn f.map h.map (C.left ∪ C.right)) :
    ∃ pair : MatchedPathPair f h U W U W A B A B δ, (∀ x, pair.alignment x=x) ∧
      (∀ x, pair.left.first 1 x=pair.right.first 1 x) ∧
      (∀ x, pair.left.last 1 x=pair.right.last 1 x) := by
  obtain ⟨F,Fl,Fr,fl,fr,fn'⟩ := lift_one_neck f P ss start C U W uL wR coords near far eg
  obtain ⟨H,Hl,Hr,hl,hr,hn⟩ := lift_one_neck h Q ss start C U W uL wR coords near far ek
  let pair : MatchedPathPair f h U W U W A B A B δ := {
    left := F, right := H, alignment := Diffeomorph.refl (𝓡∂ d) M ∞
    endpoint := fun x => by
      change (F.region 1).map x=(H.region 1).map x
      rcases C.cover x with e|e|e
      · exact (fl e).trans ((congrArg (fun z => z+shift 1) (agree (Or.inl e))).trans (hl e).symm)
      · rw [fr e,hr e]; change P.distal 1 (f.map x)=Q.distal 1 (h.map x)
        rw [endR,agree (Or.inr e)]
      · rw [fn' e,hn e,endN]
    near_mark := fun _ => Iff.rfl, far_mark := fun _ => Iff.rfl
    near_fill := EqOn.image_eq (fun x _ => (Fl x).trans (Hl x).symm)
    far_fill := EqOn.image_eq (fun x _ => (Fr x).trans ((endR x).trans (Hr x).symm)) }
  exact ⟨pair,fun _ => rfl,fun x => (Fl x).trans (Hl x).symm,
    fun x => (Fr x).trans ((endR x).trans (Hr x).symm)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
