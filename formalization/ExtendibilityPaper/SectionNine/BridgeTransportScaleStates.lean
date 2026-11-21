import ExtendibilityPaper.SectionNine.BridgeGeometricCollarReferenceScale
import ExtendibilityPaper.Quantum.TameSelectedNearbyChannel

/-! Radius comparison in the original Hilbert-space coordinates used by
Section 7, including positive joint witnesses with an arbitrary spectator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily
open TameSelectedNearbyChannel TameSelectedStateFamily ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r : ℝ}
  (p : Point b R) (hQ : 0<Q) (hQR : Q≤R)
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
  (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (K : Set N) (hr : 0<r) (hw : 8*r<Q) (hrQ : r≤Q) (buf : p.HasDataBuffer U (8*r))
local notation "small" => p.restrictScale hQ hQR
local notation "Dq" => BallDataOn.ofFiniteState (R:=Q) hU σ
local notation "Dr" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "src" => workingSource H p (8*r) (by linarith only [hr]) (hw.trans_le hQR)

include buf in
theorem original_states_scale :
    states Dq K hr hw hrQ (small) = states Dr K hr (hw.trans_le hQR) (hrQ.trans hQR) p := by
  ext ρ
  exact Set.ext_iff.mp (buffered_convex_scale (src) hU σ hr hrQ hQR buf
    (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))) _

include buf in
theorem original_states_spectator_scale (A : Type uA) [Fintype A] [DecidableEq A] :
    statesA Dq K hr hw hrQ (small) A = statesA Dr K hr (hw.trans_le hQR) (hrQ.trans hQR) p A := by
  ext ρ
  rw [TameSelectedStateFamily.mem_stateSetWithAncilla_iff,TameSelectedStateFamily.mem_stateSetWithAncilla_iff]
  apply exists_congr
  intro η
  exact and_congr (buffered_consistency_scale (src) hU σ hr hrQ hQR buf _
    ((QChannel.traceLeft A _).mapState η)) Iff.rfl

end ExtendibilityPaper.SectionNine.GeometricCollar
