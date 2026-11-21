import ExtendibilityPaper.SectionNine.ReversePhysicalUniqueness
import ExtendibilityPaper.Quantum.BoundaryGluing

/-! Application of fixed-collar uniqueness to the two independent physical
end channels, on the finite site labels of the manuscript purification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Matrix
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily
open MarkovTensor LocalPurifiabilityEntropy ImmersedStateRecovery
universe u uP
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {V : Set (Ambient d)}

/-- The admissible states on a concrete tensor-product basis, transported
to the actual annular site labels and its prescribed full spectator collar. -/
def physicalFiber (ref : Reference b Q fixed) (data : BallDataOn H V Q)
    (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
    {P X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    (e : X ≃ (P × OriginalBasis (H:=H) ref.base)) (τ : QState (P × FixedBasis H ref)) :
    Set (QState X) :=
  relabel e ⁻¹' (stateSetWithAncilla ref data (8*r) (by positivity)
    (MainScales.constants_working_width_lt hr hs) hr
    (MainScales.constants_reference_le_data hr hs) (by linarith) P τ (Region.basePoint ref))

theorem physicalFiber_subsingleton (ref : Reference b Q fixed)
    {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L} (W : RoundTerminalPath ref c L hQ hL)
    (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
    (hV : Bornology.IsBounded V) (σ : H.RegionState V hV) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 W.guard.radius⊆V)
    (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))
    {P X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    (e : X ≃ (P × OriginalBasis (H:=H) ref.base)) (τ : QState (P × FixedBasis H ref)) :
    (physicalFiber ref (BallDataOn.ofFiniteState hV σ) hr hs e τ).Subsingleton := by
  intro ρ hρ η hη
  apply ImmersedConstraints.relabel_injective e
  have recov := terminal_relative_fiber_eq_singleton W hr hs H V hV σ hmicro hsmall hguard hσ P τ
    (relabel e η) hη
  exact Set.mem_singleton_iff.mp (recov ▸ hρ)

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
variable [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N']
variable [CompactSpace M'] [T2Space M']
variable {b' : SmoothBoundary d M' N'} {fixed' : Set N'}
variable {A B C D E X Y P P' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
variable [Fintype Y] [DecidableEq Y] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']

/-- The two actual fixed-boundary readouts on one round enclosure identify
both required marginals of the independently glued bridge. The input
memberships may be witnessed by the consistent extensions across the two
seams. -/
theorem reverse_of_annular_terminal_readouts
    (ref₁ : Reference b Q fixed) (ref₂ : Reference b' Q fixed')
    {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L}
    (W₁ : RoundTerminalPath ref₁ c L hQ hL) (W₂ : RoundTerminalPath ref₂ c L hQ hL)
    (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
    (hV : Bornology.IsBounded V) (ξ : H.RegionState V hV) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 (max W₁.guard.radius W₂.guard.radius)⊆V)
    (hξ : FiniteSource.IsExtendible hV ξ (standardScheduledConfigurations d micro r))
    (e₁ : (C × B × A) ≃ (P × OriginalBasis (H:=H) ref₁.base))
    (e₂ : (C × A × D) ≃ (P' × OriginalBasis (H:=H) ref₂.base))
    (τ₁ : QState (P × FixedBasis H ref₁)) (τ₂ : QState (P' × FixedBasis H ref₂))
    (σ : QState (B × C × D × E)) (ψ : QState (A × B × C × D × E))
    (hp : IsPure ψ) (hm : partialTraceLeft ψ.val=σ.val)
    (bridge : QState (C × X × Y)) (K₁ : QChannel X (B × A)) (K₂ : QChannel Y (A × D)) :
    let data := BallDataOn.ofFiniteState (R:=Q) hV ξ
    let S₁ := physicalFiber ref₁ data hr hs e₁ τ₁
    let S₂ := physicalFiber ref₂ data hr hs e₂ τ₂
    (K₁.ancilla C).mapState (((QChannel.traceRight X Y).ancilla C).mapState bridge) ∈ S₁ →
    (K₂.ancilla C).mapState (((QChannel.traceLeft X Y).ancilla C).mapState bridge) ∈ S₂ →
    (readBC.ancilla C).mapState (relabel swapAC ψ) ∈ S₁ →
    originalACD.mapState (relabel swapAC ψ) ∈ S₂ →
    ReverseExtendible σ := by
  dsimp only
  apply reverseExtendible_of_boundary_gluings σ ψ hp hm bridge K₁ K₂
  · exact physicalFiber_subsingleton ref₁ W₁ hr hs hV ξ hmicro hsmall
      ((closedBall_subset_closedBall (le_max_left ..)).trans hguard) hξ e₁ τ₁
  · exact physicalFiber_subsingleton ref₂ W₂ hr hs hV ξ hmicro hsmall
      ((closedBall_subset_closedBall (le_max_right ..)).trans hguard) hξ e₂ τ₂

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.physicalFiber_subsingleton,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_annular_terminal_readouts] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
