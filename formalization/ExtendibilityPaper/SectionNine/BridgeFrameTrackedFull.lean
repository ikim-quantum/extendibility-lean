import ExtendibilityPaper.SectionNine.BridgeFrameTrackedThin
import ExtendibilityPaper.SectionNine.BridgeFrameTrackedWidth

/-! Comparison at arbitrary original tube widths after matching the two
attachment frames. A common compression factor is chosen for the two
whole closed tubes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem match_full_tracked_handles {g g' : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hrg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hrg' : ∀ s∈Icc (0:ℝ) 1, (materialFrame g' s).IsInvertible)
    (P : AffinePorts g) (P' : AffinePorts g')
    (hp : g 0=g' 0) (hz : g (1,0)=g' (1,0))
    (ha : P.first=P'.first) (he : P.last=P'.last) (hw : P.width=P'.width)
    (f : ImmersedRegion d M N) (f' : ImmersedRegion d M' N')
    (C : HandleCharts (d:=d) M V) (C' : HandleCharts (d:=d) M' V)
    (S : HandlePieces f C) (S' : HandlePieces f' C')
    {q c : Ambient d} {R D δ : ℝ} (hr₁ : 0<R) (hr₂ : 0<D) (hd : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c D)) (gap : ∀ x∈closedBall q R, ∀ y∈closedBall c D, δ≤dist x y)
    (W : FullHandleCharts S g (closedBall q R) (closedBall c D))
    (W' : FullHandleCharts S' g' (closedBall q R) (closedBall c D))
    (left : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3)
    (right : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1)
    (left' : ∀ x∈C'.left∩C'.neck, (C'.chart x).1≤P'.width/3)
    (right' : ∀ x∈C'.right∩C'.neck, 1-P'.width≤(C'.chart x).1)
    (hL : f.map '' S.left=f'.map '' S'.left) (hR : f.map '' S.right=f'.map '' S'.right)
    (hT : C.chart '' S.tube=C'.chart '' S'.tube)
    (hLT : C.chart '' (S.left∩S.tube)=C'.chart '' (S'.left∩S'.tube))
    (hRT : C.chart '' (S.right∩S.tube)=C'.chart '' (S'.right∩S'.tube)) :
    Nonempty (MatchedPathPair f f' S.left S.right S'.left S'.right
      (closedBall q R) (closedBall c D) (closedBall q R) (closedBall c D) δ) := by
  obtain ⟨r,hr,thin⟩ := match_thin_tracked_handles (M:=M) (M':=M') (N:=N) (N':=N') hg hg' hrg hrg' P P' hp hz ha he hw
  let b := max 1 (max W.bound W'.bound)
  have hb : 0<b := one_pos.trans_le (le_max_left ..)
  let k := min 1 (r/b)
  have hk : 0<k := lt_min one_pos (div_pos hr hb)
  have hk' : k≤1 := min_le_left .. 
  have hkb : k*b≤r := (le_div_iff₀ hb).mp (min_le_right ..)
  have width (y : V) (hy : ‖y‖≤b) : ‖k • y‖≤r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left hy hk.le).trans hkb
  obtain ⟨w,hm⟩ := W.thin hg gap hk hk'
  obtain ⟨v,hm'⟩ := W'.thin hg' gap hk hk'
  obtain ⟨a⟩ := thin (w.path.region 1) (v.path.region 1) C C' w.terminal v.terminal k hk
    ⟨hm,fun x hx => ⟨(W.width x hx).1,width _ ((W.width x hx).2.trans ((le_max_left ..).trans (le_max_right ..)))⟩,left,right⟩
    ⟨hm',fun x hx => ⟨(W'.width x hx).1,width _ ((W'.width x hx).2.trans ((le_max_right ..).trans (le_max_right ..)))⟩,left',right'⟩
    (w.near_occupied.trans (hL.trans v.near_occupied.symm))
    (w.far_occupied.trans (hR.trans v.far_occupied.symm))
    (by simpa only [w.tube_eq,v.tube_eq] using hT)
    (by simpa only [w.near_eq,w.tube_eq,v.near_eq,v.tube_eq] using hLT)
    (by simpa only [w.far_eq,w.tube_eq,v.far_eq,v.tube_eq] using hRT)
    q c R D δ hr₁ hr₂ hd hdis gap
  have a' : MatchedPathPair (w.path.region 1) (v.path.region 1) S.left S.right S'.left S'.right
      (closedBall q R) (closedBall c D) (closedBall q R) (closedBall c D) δ := by
    simpa only [w.near_eq,w.far_eq,v.near_eq,v.far_eq] using a
  exact ⟨a'.prepend w.path v.path (w.path.boundary 1) (v.path.boundary 1) (fun _ => rfl)
    (fun _ => rfl) w.near_fill w.far_fill v.near_fill v.far_fill⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
