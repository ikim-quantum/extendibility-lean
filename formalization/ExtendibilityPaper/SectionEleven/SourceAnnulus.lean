import ExtendibilityPaper.SectionEleven.LocalizedEnergy
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-! The excited state supplies the positive witness on the initial annulus.
The argument tests each embedded ball branch and retains its correlations
with an arbitrary finite exterior. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionEleven
open FiniteSystem SectionTen ImmersedConstraints Set Metric

universe u v w uA

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {ι : Type*} (K : LocalHamiltonian H.siteBasis ι)
variable (s : Source H P) {W V : Set P} (hW : InjOn s.map W)
variable {Z U : Set E} (hZ : Bornology.IsBounded Z) (hWZ : s.map '' W ⊆ Z)
variable {X : Finset H.Site} {σ ρ : GlobalState H.siteBasis}
variable (hσ : ZeroOutside K ∅ σ) (hρ : ZeroOutside K X ρ)
variable {r R : ℝ} (hr : r ≤ R)

/-- Every admitted branch has a finite LTQO buffer outside the excitation.
The buffer may differ for different branches. -/
def LTQOBuffers : Prop :=
  ∀ q : ReferenceQuery s U W R r, ∃ D : Finset H.Site,
    ∃ hD : H.regionSites (ball q.center r) isBounded_ball ⊆ D,
      K.LTQO hD ∧ Disjoint D X

omit [CompactSpace P] in
/-- For a round excitation, clearance of the extended annulus puts every
buffered reference ball outside the hole. -/
theorem ltqoBuffers_of_clearance (x₀ : E) (radius buffer : ℝ)
    (hrpos : 0 < r) (hbuffer : r ≤ buffer)
    (hclear : ∀ z ∈ s.map '' W, radius + buffer ≤ dist z x₀)
    (hltqo : ∀ c : E, K.LTQO (H.regionSites_mono isBounded_ball isBounded_ball
      (ball_subset_ball (x := c) hbuffer))) :
    LTQOBuffers K s (U := U) (W := W) (R := R) (r := r)
      (X := H.regionSites (closedBall x₀ radius) isBounded_closedBall) := by
  intro q
  refine ⟨_, _, hltqo q.center, Finset.disjoint_left.mpr ?_⟩
  intro i hi hX
  have hc := hclear q.center
    (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset (mem_ball_self hrpos))
  have hi' := mem_ball.mp ((H.mem_regionSites _ _ _).mp hi)
  have hX' := mem_closedBall.mp ((H.mem_regionSites _ _ _).mp hX)
  have ht := dist_triangle q.center (H.position i) x₀
  rw [dist_comm q.center (H.position i)] at ht
  linarith

include hσ hρ

theorem excitedSource_consistent (hbuf : LTQOBuffers K s (U := U) (W := W)
    (R := R) (r := r) (X := X)) :
    IsConsistentOn s (BallDataOn.ofGlobalState (U := U) σ) W r hr
      ((FiniteEmbeddedWitness.toSource s hW hZ hWZ).mapState (ρ.state (H.regionSites Z hZ))) := by
  apply (isConsistentOn_iff_reference_equations s _ W hr _).mpr
  intro q
  obtain ⟨D, hD, hltqo, hDX⟩ := hbuf q
  have he : q.branch.toPhysical.mapState
      ((s.restriction q.patch_subset).mapState
        ((FiniteEmbeddedWitness.toSource s hW hZ hWZ).mapState (ρ.state (H.regionSites Z hZ)))) =
      (H.restriction isBounded_ball (hZ.subset hWZ)
        (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset)).mapState
        ((FiniteEmbeddedWitness.toPhysical s hW (hZ.subset hWZ)).mapState
          ((FiniteEmbeddedWitness.toSource s hW hZ hWZ).mapState (ρ.state (H.regionSites Z hZ)))) :=
    QState.ext (FiniteEmbeddedWitness.branch_readout s hW (hZ.subset hWZ)
      q.branch q.patch_subset _)
  rw [he, FiniteEmbeddedWitness.toPhysical_toSource, H.restriction_trans]
  exact (ρ.consistent _).trans
    ((ltqo_marginal K hσ hρ hD hltqo hDX).trans (σ.consistent _).symm)

/-- The joint state on the visible source region has the required positive
outer witness even when its exterior is entangled with the excitation. -/
theorem excitedSource_mem_informationConvexWithAncilla
    (hbuf : LTQOBuffers K s (U := U) (W := W) (R := R) (r := r) (X := X))
    (hVW : V ⊆ W) (A : Type uA) [Fintype A] [DecidableEq A]
    (ω : QState (A × H.RegionBasis Z hZ))
    (hω : (QChannel.traceLeft A _).mapState ω = ρ.state (H.regionSites Z hZ)) :
    ((FiniteEmbeddedWitness.toSource s (hW.mono hVW) hZ ((image_mono hVW).trans hWZ)).ancilla A).mapState ω ∈
      (constraints s (BallDataOn.ofGlobalState (U := U) σ) W r hr).informationConvexWithAncilla A
        (s.regionSites_mono hVW) := by
  refine ⟨((FiniteEmbeddedWitness.toSource s hW hZ hWZ).ancilla A).mapState ω, ?_,
    FiniteEmbeddedWitness.restriction_toSource_ancilla s hW hZ hWZ hVW A ω⟩
  change IsConsistentOn s _ W r hr _
  have ht : (QChannel.traceLeft A _).mapState
      (((FiniteEmbeddedWitness.toSource s hW hZ hWZ).ancilla A).mapState ω) =
      (FiniteEmbeddedWitness.toSource s hW hZ hWZ).mapState ((QChannel.traceLeft A _).mapState ω) :=
    QState.ext (ancilla_traceLeft (FiniteEmbeddedWitness.toSource s hW hZ hWZ) ω.val)
  rw [ht, hω]
  exact excitedSource_consistent K s hW hZ hWZ hσ hρ hr hbuf

end ExtendibilityPaper.SectionEleven
