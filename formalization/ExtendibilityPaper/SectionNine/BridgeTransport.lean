import ExtendibilityPaper.SectionNine.FiberCausal
import ExtendibilityPaper.SectionNine.FiberCoordinates
import ExtendibilityPaper.MainRelativeTransportGlobal
import ExtendibilityPaper.Quantum.PhysicalFixedCollar

/-! Transport of the two annular vacuum conditions when both annuli lie on
the fixed physical collar. Their two marginals are tested independently.
The joint condition uses the marginal on their union. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine
open FiniteSystem Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameRelativeStateFamily

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (F : Reference b R fixed) (data : BallData H R)
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (A : Type uA) [Fintype A] [DecidableEq A]

/-- Impose a test on the true joint spectator–collar density. In particular,
one can fix several partial traces while leaving the correlations between
them free. -/
def frozenCollarFiber (test : QState (A × FixedBasis H F) → Prop) (p : Region F) :
    StateSet (A × OriginalBasis (H := H) p.val) :=
  {ρ | ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) A fixed hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) p.val ∧
    test (((readout H F p).ancilla A).mapState ρ)}

/-- The same actual physical forward and inverse path channels work for a
union of complete collar fibers. A fresh complete fiber is chosen at each
input density, so the test need not prescribe a joint collar state. -/
def frozenCollarComparison (test : QState (A × FixedBasis H F) → Prop)
    {p q : Region F} (γ : Path p q) :
    ChannelIso (frozenCollarFiber F data hr hscale A test p)
      (frozenCollarFiber F data hr hscale A test q) := by
  let C := (TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
    hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      (γ.map (TameRelativePointBridge.continuous_global F (8*r)))
  let rel := TameRelativeTransport.relativeTransport F data hr hmicro hsmall hscale hdata A
  refine ⟨C.forward.ancilla A,C.backward.ancilla A,?_,?_,?_,?_⟩
  · intro ρ hρ
    let τ := ((readout H F p).ancilla A).mapState ρ
    have h := ((rel τ).transport.comparison γ).forward_mem ρ ⟨hρ.1,rfl⟩
    rw [TameRelativeTransport.relativeTransport_forward F data hr hmicro hsmall hscale hdata A τ γ] at h
    exact ⟨h.1,h.2.symm ▸ hρ.2⟩
  · intro ρ hρ
    let τ := ((readout H F q).ancilla A).mapState ρ
    have h := ((rel τ).transport.comparison γ).backward_mem ρ ⟨hρ.1,rfl⟩
    rw [TameRelativeTransport.relativeTransport_backward F data hr hmicro hsmall hscale hdata A τ γ] at h
    exact ⟨h.1,h.2.symm ▸ hρ.2⟩
  · intro ρ hρ
    let τ := ((readout H F p).ancilla A).mapState ρ
    have h := ((rel τ).transport.comparison γ).backward_forward ρ ⟨hρ.1,rfl⟩
    rw [TameRelativeTransport.relativeTransport_forward F data hr hmicro hsmall hscale hdata A τ γ,
      TameRelativeTransport.relativeTransport_backward F data hr hmicro hsmall hscale hdata A τ γ] at h
    exact h
  · intro ρ hρ
    let τ := ((readout H F q).ancilla A).mapState ρ
    have h := ((rel τ).transport.comparison γ).forward_backward ρ ⟨hρ.1,rfl⟩
    rw [TameRelativeTransport.relativeTransport_forward F data hr hmicro hsmall hscale hdata A τ γ,
      TameRelativeTransport.relativeTransport_backward F data hr hmicro hsmall hscale hdata A τ γ] at h
    exact h

abbrev collarSites := H.regionSites (PhysicalFixedCollar.physicalRegion F)
  (PhysicalFixedCollar.physicalRegion_bounded F)

/-- Physical marginal in the ambient lattice labels, including both
endpoints of the closed fixed collar. -/
def collarVacuum (σ : GlobalState H.siteBasis) {S : Finset H.Site}
    (hS : S ⊆ collarSites (H := H) F) (τ : QState (A × FixedBasis H F)) : Prop :=
  restrictState (H := H.siteBasis) hS ((PhysicalFixedCollar.toPhysical H F).mapState
    ((QChannel.traceLeft A _).mapState τ)) = σ.state S

variable (σ : GlobalState H.siteBasis) {S₁ S₂ : Finset H.Site}
variable (h₁ : S₁ ⊆ collarSites (H := H) F) (h₂ : S₂ ⊆ collarSites (H := H) F)

/-- Proposition 9.5 for a deformation fixing the two physical annuli.
Separate freezing makes no assumption on their joint marginal. -/
def separateAnnuliComparison {p q : Region F} (γ : Path p q) :=
  frozenCollarComparison F data hr hmicro hsmall hscale hdata A
    (fun τ => collarVacuum F A σ h₁ τ ∧ collarVacuum F A σ h₂ τ) γ

/-- The very same path construction transports the joint vacuum fiber. -/
def jointAnnuliComparison {p q : Region F} (γ : Path p q) :=
  frozenCollarComparison F data hr hmicro hsmall hscale hdata A
    (collarVacuum F A σ (Finset.union_subset h₁ h₂)) γ

end ExtendibilityPaper.SectionNine
