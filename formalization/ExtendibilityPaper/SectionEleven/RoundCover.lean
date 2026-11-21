import ExtendibilityPaper.Quantum.EmbeddedCircuitProvenance
import ExtendibilityPaper.SectionTen.LocalHamiltonian

/-! Finite-range interactions near a round hole and an outer spherical collar. -/

noncomputable section
namespace ExtendibilityPaper.SectionEleven
open Set Metric ImmersedConstraints SectionTen

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {ι : Type*} (K : LocalHamiltonian H.siteBasis ι)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {V W : Set P} (hbV : Bornology.IsBounded (s.map '' V))
variable (outer hole : E) (L radius r R : ℝ)

omit [CompactSpace P] in
/-- A term avoiding the hole is visible in a single reference ball or
entirely within the exterior and its fixed width-r collar. The witness
image includes a width-r strip into the hole. -/
theorem round_term_cover (he : Topology.IsEmbedding s.map)
    (hvis : closedBall outer L \ closedBall hole radius ⊆ s.map '' V)
    (hhost : ball outer L \ closedBall hole (radius-r) ⊆ s.map '' W)
    {C : Finset H.Site}
    (hcollar : ∀ i : H.Site, H.position i ∈ closedBall outer L →
      L-r ≤ dist (H.position i) outer → i ∈ C)
    (hrange : ∀ j, ∀ a ∈ K.support j, ∀ b ∈ K.support j, dist (H.position a) (H.position b) < r)
    (i : ι) (hY : Disjoint (K.support i) (H.regionSites (closedBall hole radius) isBounded_closedBall)) :
    ((K.support i ⊆ H.regionSites (s.map '' V) hbV) ∧
      ∃ q : ReferenceQuery s univ W R r,
        K.support i ⊆ H.regionSites (ball q.center r) isBounded_ball) ∨
      K.support i ⊆ (K.support i \ H.regionSites (closedBall outer L) isBounded_closedBall) ∪ C := by
  classical
  by_cases hh : ∃ a ∈ K.support i, H.position a ∈ closedBall outer L ∧ a ∉ C
  · obtain ⟨a, ha, haB, haC⟩ := hh
    have haCore : dist (H.position a) outer < L-r :=
      lt_of_not_ge (fun h => haC (hcollar a haB h))
    have outside (j : H.Site) (hj : j ∈ K.support i) : H.position j ∉ closedBall hole radius :=
      fun h => Finset.disjoint_left.mp hY hj ((H.mem_regionSites _ _ _).mpr h)
    have houter : ball (H.position a) r ⊆ ball outer L := by
      intro z hz
      apply mem_ball.mpr
      have := dist_triangle z (H.position a) outer
      linarith [mem_ball.mp hz]
    have hinner : ball (H.position a) r ⊆ (closedBall hole (radius-r))ᶜ := by
      intro z hz hin
      have hdist : radius < dist (H.position a) hole := lt_of_not_ge (outside a ha)
      have htri := dist_triangle (H.position a) z hole
      rw [dist_comm (H.position a) z] at htri
      linarith [mem_ball.mp hz, mem_closedBall.mp hin]
    have hphys : ball (H.position a) r ⊆ s.map '' W := fun z hz =>
      hhost ⟨houter hz, hinner hz⟩
    let branch := s.embeddedBallSection he (H.position a) r (hphys.trans (image_subset_range _ _))
    have hbranch : branch.patch ⊆ W := by
      rw [s.ballSection_patch_eq_preimage he.injective]
      intro z hz
      obtain ⟨y, hy, heq⟩ := hphys hz
      exact he.injective heq ▸ hy
    left
    constructor
    · intro j hj
      exact (H.mem_regionSites _ _ _).mpr (hvis ⟨ball_subset_closedBall
        (houter (mem_ball.mpr (hrange i j hj a ha))), outside j hj⟩)
    · refine ⟨⟨H.position a, branch, hbranch, subset_univ _⟩, ?_⟩
      intro j hj
      exact (H.mem_regionSites _ _ _).mpr (mem_ball.mpr (hrange i j hj a ha))
  · right
    intro j hj
    by_cases hjB : H.position j ∈ closedBall outer L
    · exact Finset.mem_union_right _ (by
        by_contra hjC
        exact hh ⟨j, hj, hjB, hjC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,
        fun hj' => hjB ((H.mem_regionSites _ _ _).mp hj')⟩)

end ExtendibilityPaper.SectionEleven
