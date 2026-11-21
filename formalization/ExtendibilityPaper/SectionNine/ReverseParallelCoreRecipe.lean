import ExtendibilityPaper.SectionNine.ReverseParallelCoreCut

/-! The two closed occupied arms in the selected physical recipe meet
exactly on the equatorial disk of the inward core. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReverseParallelCore
open Set Metric Geometry MicroRecipe Topology

variable {d : ℕ} [NeZero d] {J : SmoothDiskEmbedding d} {i : Fin d}
  {q : Configuration (Ambient d)} {a : ℝ}

omit [NeZero d] in
private theorem far_closure {S : Set (Ambient d)} {x : Ambient d} {r : ℝ}
    (hr : 0 < r) (h : ∀ y ∈ S, r < dist x y) : x ∉ closure S := by
  intro hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx r hr
  exact (h y hy).not_gt hd

private theorem at_boundary {S : Set (Ambient d)} (hs : Disjoint S J.image)
    {x : Ambient d} (hx : x ∈ closure S) (hc : x ∈ J.image) :
    x ∈ range J.boundaryMap := by
  rw [J.boundaryMap_range_eq_frontier, frontier, J.isClosed_image.closure_eq]
  exact ⟨hc, fun hi => disjoint_left.mp ((hs.mono_right interior_subset).closure_left
    isOpen_interior) hx hi⟩

/-- Separation survives closing both arms. In particular no extra component
of their overlap appears at the edges of the erased region. -/
theorem OccupiedCut.closed_overlap (H : OccupiedCut J i q a) (ha : 0 < a)
    (sep : ∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y) :
    closure (q.B ∪ lowerBody J i) ∩ closure (q.D ∪ upperBody J i) = cut J i := by
  have coord : Continuous (fun x : RoundBall.Source d => x.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val
  have closedL : IsClosed (lowerBody J i) := J.isClosedEmbedding_map.isClosedMap _
    (isClosed_le coord continuous_const)
  have closedU : IsClosed (upperBody J i) := J.isClosedEmbedding_map.isClosedMap _
    (isClosed_le continuous_const coord)
  have bU : Disjoint (closure q.B) (upperBody J i) := by
    apply disjoint_left.mpr
    rintro _ hb ⟨p,hp,rfl⟩
    have sepBC := q.disjoint_BC
    rw [← H.image] at sepBC
    obtain ⟨n,hn⟩ := at_boundary sepBC hb ⟨p,rfl⟩
    have hp' : RoundBall.boundaryInclusion d n = p := J.injective hn
    have he : J.map p ∈ J.upperPatch i := ⟨n,by rw [←hp'] at hp; exact hp,hn⟩
    exact far_closure (by positivity : 0 < a/8) (H.upper_clear _ he) hb
  have lD : Disjoint (lowerBody J i) (closure q.D) := by
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ hd
    have sepDC := q.disjoint_CD.symm
    rw [← H.image] at sepDC
    obtain ⟨n,hn⟩ := at_boundary sepDC hd ⟨p,rfl⟩
    have hp' : RoundBall.boundaryInclusion d n = p := J.injective hn
    have he : J.map p ∈ J.lowerPatch i := ⟨n,by rw [←hp'] at hp; exact hp,hn⟩
    exact far_closure (by positivity : 0 < a/8) (H.lower_clear _ he) hd
  have bD : Disjoint (closure q.B) (closure q.D) := by
    apply disjoint_left.mpr
    intro x hb hd
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hb (a/8) (by positivity)
    obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hd (a/8) (by positivity)
    have h := dist_triangle_left y z x
    linarith [sep y hy z hz, dist_comm y x, dist_comm z x]
  rw [closure_union, closure_union, closedL.closure_eq, closedU.closure_eq, ← half_inter]
  ext x
  simp only [mem_union,mem_inter_iff]
  constructor
  · rintro ⟨hb|hl,hd|hu⟩
    · exact False.elim (disjoint_left.mp bD hb hd)
    · exact False.elim (disjoint_left.mp bU hb hu)
    · exact False.elim (disjoint_left.mp lD hl hd)
    · exact ⟨hl,hu⟩
  · exact fun h => ⟨Or.inr h.1,Or.inr h.2⟩

/-- From the original recipe one obtains a stronger physical configuration
whose two closed arms overlap precisely on the flat cross-section of a
single smooth disk parametrizing its literal C region. -/
theorem exists_closed_occupied_cut {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      Configuration.Stronger q p.configuration ∧ q.C = (F.configuration j a).C ∧
      q.support = (F.configuration j a).support ∧
      (∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y) ∧ OccupiedCut J j q a ∧
      closure (q.B ∪ lowerBody J j) ∩ closure (q.D ∪ upperBody J j) = cut J j := by
  dsimp only
  have ha := mul_pos hm hr
  obtain ⟨F,hT,hreach,hstrong,_,_⟩ := p.exists_smooth_scale_reduction
    (by linarith : 0 < 2*m) (by norm_num : (0:ℝ)<4) hr hlarge
  rw [show 4*(2*m*r)=8*(m*r) by ring] at hT hreach
  rw [show 2*m*r=2*(m*r) by ring] at hstrong
  let j := Fin.last n
  let Z := balancedBand F j (m*r) (m*r/4)
  have houter : Z ⊆ balancedBand F j (m*r) (m*r/2) :=
    fun _ h => ⟨h.1,h.2.trans (by linarith : m*r/4 ≤ m*r/2)⟩
  have hsub : Z ⊆ (F.configuration j (m*r)).B ∪ (F.configuration j (m*r)).D ∪
      (F.configuration j (m*r)).E := by
    intro x hx
    have sides := hx.1
    change x ∈ (_ \ _) ∪ (_ \ _) ∪ (_ ∩ _)
    simp only [mem_union,mem_inter_iff,mem_sdiff] at *
    tauto
  let q := enlargeErased (F.configuration j (m*r)) Z hsub
  obtain ⟨order,sep⟩ := separated_equator F j ha Z (Subset.refl _) houter
  obtain ⟨J,H⟩ := exists_occupiedCut j F ha hT Z (Subset.refl _) hsub
  refine ⟨F,J,q,hT,hreach,order.trans hstrong,rfl,?_,sep,H,H.closed_overlap ha sep⟩
  ext x
  change x ∈ ((_ \ _) ∪ _ ∪ (_ \ _) ∪ (_ ∪ Z)) ↔ x ∈ _
  have hz := @hsub x
  simp only [Configuration.support,mem_sdiff,mem_union] at *
  tauto

end ExtendibilityPaper.SectionNine.ReverseParallelCore
#print axioms ExtendibilityPaper.SectionNine.ReverseParallelCore.exists_closed_occupied_cut
