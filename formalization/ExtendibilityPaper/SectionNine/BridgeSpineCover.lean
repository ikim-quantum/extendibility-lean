import ExtendibilityPaper.SectionNine.BridgeSpinePorts
import ExtendibilityPaper.SectionNine.BridgeFrameJoin

/-! Compress the source so that the two overlaps with the neck land in
arbitrarily small, physically distinct port neighborhoods. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem compress_to_port_cover (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (avoid : Ambient d → Ambient d) :
    ∃ (p q : Ambient d), p≠q ∧ avoid p≠q ∧ ∀ ε>0, ∃ (G : ℝ → ImmersedRegion d M N) (L R T : Set M),
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (G z.1).map z.2) ∧
      (∀ x, (G 0).map x=f.map x) ∧ (∀ t, (G t).boundary=f.boundary) ∧
      (∀ t, EqOn (G t).map f.map (j.map ⁻¹' (closedBall u a ∪ closedBall v a))) ∧
      IsOpen L ∧ IsOpen R ∧ IsOpen T ∧ Disjoint L R ∧ (∀ x, x∈L ∨ x∈R ∨ x∈T) ∧
      j.map ⁻¹' closedBall u a ⊆ L ∧ j.map ⁻¹' closedBall v a ⊆ R ∧
      MapsTo (G 1).map (L ∩ T) (closedBall p ε) ∧ MapsTo (G 1).map (R ∩ T) (closedBall q ε) := by
  obtain ⟨b,p,q,hb,neq,neq₁,hp,hq⟩ := distinct_spine_ports j f ij u v hu hv sep (hra.trans ha) model avoid
  refine ⟨f.map p,f.map q,neq,neq₁,?_⟩
  intro ε he
  let h (x : M) := dist (j.map x) u
  have ch : Continuous h := j.map.contMDiff.continuous.dist continuous_const
  let P := {x : M | h x<1} ∩ f.map ⁻¹' ball (f.map p) ε
  let Q := {x : M | 1<h x} ∩ f.map ⁻¹' ball (f.map q) ε
  let A := {x : M | h x<3/4} ∪ P
  let B := {x : M | b<h x} ∪ Q
  let C := ({x : M | 3/4<h x} ∩ {x : M | h x<b}) ∪ (P ∪ Q)
  have oP : IsOpen P := (isOpen_lt ch continuous_const).inter (isOpen_ball.preimage f.map.contMDiff.continuous)
  have oQ : IsOpen Q := (isOpen_lt continuous_const ch).inter (isOpen_ball.preimage f.map.contMDiff.continuous)
  have oA : IsOpen A := (isOpen_lt ch continuous_const).union oP
  have oB : IsOpen B := (isOpen_lt continuous_const ch).union oQ
  have oC : IsOpen C := ((isOpen_lt continuous_const ch).inter (isOpen_lt ch continuous_const)).union (oP.union oQ)
  have low {x : M} (hx : x∈A) : h x<1 := hx.elim (fun l => lt_trans l (by norm_num)) And.left
  have high {x : M} (hx : x∈B) : 1<h x := hx.elim (lt_trans hb.1) And.left
  have first {x : M} (hx : j.map x∈closedBall u a) : x∈A :=
    Or.inl ((mem_closedBall.mp hx).trans_lt (ha.trans (by norm_num)))
  have last {x : M} (hx : j.map x∈closedBall v a) : x∈B := by
    have triangle := dist_triangle u (j.map x) v
    rw [dist_comm u (j.map x)] at triangle
    exact Or.inl (show b<dist (j.map x) u by linarith [mem_closedBall.mp hx,hb.2])
  have inside : j.map ⁻¹' (closedBall u a ∪ closedBall v a ∪ segment ℝ u v) ⊆ A ∪ B ∪ C := by
    intro x hx
    rcases hx with (hu|hv)|hs
    · exact Or.inl (Or.inl (first hu))
    · exact Or.inl (Or.inr (last hv))
    rcases lt_trichotomy (h x) (3/4) with l|eq|l
    · exact Or.inl (Or.inl (Or.inl l))
    · have ex := hp x hs eq
      exact Or.inl (Or.inl (Or.inr ⟨by change h x<1; linarith,by simp [ex,he]⟩))
    rcases lt_trichotomy (h x) b with m|eq|m
    · exact Or.inr (Or.inl ⟨l,m⟩)
    · have ex := hq x hs eq
      exact Or.inl (Or.inr (Or.inr ⟨by change 1<h x; linarith [hb.1],by simp [ex,he]⟩))
    · exact Or.inl (Or.inr (Or.inl m))
  obtain ⟨e,G,sm,_,_,start,fix,small,bG,act,sG,gfix⟩ :=
    compress_material_source j f ij u v hu hv sep hr hra ha model _ ((oA.union oB).union oC) inside
  have ce : Continuous (e 1) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨G,e 1 ⁻¹' A,e 1 ⁻¹' B,e 1 ⁻¹' C,sG,fun x => (act 0 x).trans (congrArg f.map (start x)),
    bG,gfix,oA.preimage ce,oB.preimage ce,oC.preimage ce,disjoint_left.mpr (fun {_} l r => (low l).not_gt (high r)),?_,?_,?_,?_,?_⟩
  · intro x; exact or_assoc.mp (small (mem_range_self x))
  · intro x hx; change e 1 x∈A; rw [fix 1 (Or.inl hx)]; exact first hx
  · intro x hx; change e 1 x∈B; rw [fix 1 (Or.inr hx)]; exact last hx
  · rintro x ⟨hl,ht⟩; rw [act]
    have gate : e 1 x∈P := by
      rcases ht with band|gp|gq
      · exact hl.resolve_left ((show 3/4<h (e 1 x) from band.1).not_gt)
      · exact gp
      · exact ((low hl).not_gt gq.1).elim
    exact ball_subset_closedBall gate.2
  · rintro x ⟨hr',ht⟩; rw [act]
    have gate : e 1 x∈Q := by
      rcases ht with band|gp|gq
      · exact hr'.resolve_left ((show h (e 1 x)<b from band.2).not_gt)
      · exact ((high hr').not_gt gp.1).elim
      · exact gq
    exact ball_subset_closedBall gate.2

end ExtendibilityPaper.SectionNine.BridgeSpine
