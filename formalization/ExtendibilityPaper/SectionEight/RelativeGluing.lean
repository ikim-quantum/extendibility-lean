import ExtendibilityPaper.Quantum.BoundaryGluingTame
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-! Corollary 8.7 on a common extended source. The relative output has an
actual consistent witness and retains the prescribed ancilla–collar density
matrix, including correlations with the exterior spectator. -/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints
open Set MarkovGluing MarkovTensor
universe u v w q
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] {s : Source H P}
variable {M N coreL coreR B C fixed : Set P} {U : Set E} {R r : ℝ}

theorem relative_gluing_fixed_collar (split : s.SeamSplit M N B C)
    (hl : coreL ⊆ M) (hright : coreR ⊆ N) (hfix : fixed ⊆ coreL)
    (data : BallDataOn H U R) (hr : r ≤ R) (balls : AdmittedBallsInOnePart s U R r M N)
    (Q : Type q) [Fintype Q] [DecidableEq Q]
    (σ : QState (Q × s.RegionBasis M)) (σ' : s.RegionState N)
    (hσ : IsConsistentOn s data M r hr (Source.ptQ Q σ))
    (hσ' : IsConsistentOn s data N r hr σ') (agree : s.SeamAgree M N (Source.ptQ Q σ) σ')
    (hmL : conditionalMutualInfo (relabel (Source.leftEquivAnc split Q) σ) = 0)
    (hmR : conditionalMutualInfo (relabel (Source.rightEquiv split) σ') = 0)
    (reference : QState (Q × s.RegionBasis fixed))
    (href : ((s.restriction (hfix.trans hl)).ancilla Q).mapState σ = reference) :
    ∃ τ : QState (Q × s.RegionBasis (coreL ∪ coreR)),
      τ ∈ (constraints s data (M ∪ N) r hr).informationConvexWithAncilla Q
        (s.regionSites_mono (union_subset_union hl hright)) ∧
      ((s.restriction (hfix.trans subset_union_left : fixed ⊆ coreL ∪ coreR)).ancilla Q).mapState τ = reference ∧
      ((s.restriction (subset_union_left : coreL ⊆ coreL ∪ coreR)).ancilla Q).mapState τ =
        ((s.restriction hl).ancilla Q).mapState σ ∧
      (s.restriction (subset_union_right : coreR ⊆ coreL ∪ coreR)).mapState (Source.ptQ Q τ) =
        (s.restriction hright).mapState σ' := by
  obtain ⟨_, hΦ⟩ := boundary_gluing_rel split data hr balls σ' hσ' hmR
  obtain ⟨ω,he,_,hL,hR,_⟩ := hΦ Q σ hσ agree hmL
  let hcore := union_subset_union hl hright
  let τ := ((s.restriction hcore).ancilla Q).mapState ω
  refine ⟨τ,?_,?_,?_,?_⟩
  · exact (BoundaryGluingTame.mem_informationConvexWithAncilla_iff s data hcore hr Q τ).mpr ⟨ω,he,rfl⟩
  · dsimp only [τ]
    rw [s.restriction_trans_ancilla, ← href, ← hL, s.restriction_trans_ancilla]
  · dsimp only [τ]
    rw [s.restriction_trans_ancilla, ← hL, s.restriction_trans_ancilla]
  · dsimp only [τ]
    rw [Source.ptQ_ancilla, s.restriction_trans, ← hR, s.restriction_trans]

end ExtendibilityPaper.ImmersedConstraints
