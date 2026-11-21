import ExtendibilityPaper.SectionNine.BridgeFrameFixedWidth
import ExtendibilityPaper.SectionNine.BridgeFrameTrackedPair
import ExtendibilityPaper.SectionNine.BridgeFrameMatchedComparison

/-! Tracked thinning of a full-width marked tube. The material sheets and
their physical occupied cap images agree throughout the change in width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

structure FullHandleCharts {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} (S : HandlePieces f C)
    (g : ℝ × V → Ambient d) (F D : Set (Ambient d)) where
  material : ∀ x∈C.neck, f.map x=g (C.chart x)
  regular : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck, Injective (fderiv ℝ g (compress k (C.chart x)))
  bound : ℝ
  width : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤bound
  near : LabelledPortSheet g F (f.map '' S.left)
  far : LabelledPortSheet g D (f.map '' S.right)
  near_overlap : MapsTo C.chart (C.left∩C.neck) near.sheet
  far_overlap : MapsTo C.chart (C.right∩C.neck) far.sheet

private def recoveredPieces {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    (S : HandlePieces f C) (h : ImmersedRegion d M N) (L R : Ambient d ≃ₘ[ℝ] Ambient d)
    (hl : ∀ x∈S.left, h.map x=L (f.map x)) (hr : ∀ x∈S.right, h.map x=R (f.map x)) :
    HandlePieces h C where
  left := S.left
  right := S.right
  tube := S.tube
  closed_left := S.closed_left
  closed_right := S.closed_right
  closed_tube := S.closed_tube
  cover := S.cover
  in_left := S.in_left
  in_right := S.in_right
  dense_neck := S.dense_neck
  continuous_tube := S.continuous_tube
  left_embedded := fun _ hx _ hy eq => S.left_embedded hx hy (L.injective ((hl _ hx).symm.trans (eq.trans (hl _ hy))))
  right_embedded := fun _ hx _ hy eq => S.right_embedded hx hy (R.injective ((hr _ hx).symm.trans (eq.trans (hr _ hy))))
  tube_chart := S.tube_chart

structure MarkedWidthReduction {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    (S : HandlePieces f C) (F D : Set (Ambient d)) (δ : ℝ) where
  path : TrackedMaterialPath f S.left S.right F D δ
  terminal : HandlePieces (path.region 1) C
  near_eq : terminal.left=S.left
  far_eq : terminal.right=S.right
  tube_eq : terminal.tube=S.tube
  near_fill : path.first 1 '' F=F
  far_fill : path.last 1 '' D=D
  near_occupied : (path.region 1).map '' terminal.left=f.map '' S.left
  far_occupied : (path.region 1).map '' terminal.right=f.map '' S.right

theorem FullHandleCharts.thin {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} {S : HandlePieces f C}
    {g : ℝ × V → Ambient d} {F D : Set (Ambient d)} (W : FullHandleCharts S g F D)
    (hg : ContDiff ℝ ∞ g) {δ : ℝ} (hgap : ∀ x∈F, ∀ y∈D, δ≤dist x y)
    {k : ℝ} (hk : 0<k) (hk' : k≤1) :
    ∃ w : MarkedWidthReduction S F D δ, ∀ x∈C.neck, (w.path.region 1).map x=g (compress k (C.chart x)) := by
  obtain ⟨q,H,J,hb,hs,hz,hl,hr,hfix,hH,hJ,hH₀,hJ₀,hend⟩ :=
    thin_material_handle_with_fixed_caps f C g hg W.material W.regular W.near W.far W.near_overlap W.far_overlap k hk hk'
  let p : TrackedMaterialPath f S.left S.right F D δ :=
    ⟨q,H,J,hb,hs,hH,hJ,hz,hH₀,hJ₀,fun t x hx => hl t x (S.in_left hx),fun t x hx => hr t x (S.in_right hx),
      fun t _ => by rw [(hfix t).1,(hfix t).2.1]; exact hgap⟩
  let B := recoveredPieces S (q 1) (H 1) (J 1) (p.at_first 1) (p.at_last 1)
  refine ⟨⟨p,B,rfl,rfl,rfl,(hfix 1).1,(hfix 1).2.1,?_,?_⟩,hend⟩
  · change (q 1).map '' S.left=f.map '' S.left
    calc
      _ = (H 1 ∘ f.map) '' S.left := EqOn.image_eq (p.at_first 1)
      _ = _ := by rw [image_comp,(hfix 1).2.2.1]
  · change (q 1).map '' S.right=f.map '' S.right
    calc
      _ = (J 1 ∘ f.map) '' S.right := EqOn.image_eq (p.at_last 1)
      _ = _ := by rw [image_comp,(hfix 1).2.2.2]

end ExtendibilityPaper.SectionNine.BridgeFrame
