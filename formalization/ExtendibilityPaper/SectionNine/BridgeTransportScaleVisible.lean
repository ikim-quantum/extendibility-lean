import ExtendibilityPaper.SectionNine.BridgeTransportScaleAction
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportFixed

/-! Equality on the literal visible density matrices of a moving host,
in the coordinates of the Section 9 channel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe MovingAnnuli
open TameSelectedNearbyChannel TameSelectedQuantumChart TameSelectedTransport ImmersedConstraints
universe u v w
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r micro : ℝ}
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] (p : P → Point b R) (hp : Continuous p) (hQ : 0<Q) (hQR : Q≤R)
  (x y : P) (γ : Path x y) (U : Set (Ambient d)) (buf : ∀ t, (p t).HasDataBuffer U (8*r))
  (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hr : 0<r) (hm : 0<micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
  (sq : r≤(MainScales.constants d).macroscopic*Q) (sr : r≤(MainScales.constants d).macroscopic*R)
local notation "Dq" => BallDataOn.ofFiniteState (R:=Q) hU σ
local notation "Dr" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "cfg" => standardScheduledConfigurations d micro r
local notation "hw" => MainScales.constants_working_width_lt hr sr
local notation "ref" => MainScales.constants_reference_le_data hr sr
local notation "Σ" => informationConvexOn (workingSource H (p x) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw) Dr
  (visibleRegion b (8*r)) (witnessRegion b (8*r) (2*r))
  (visibleRegion_subset_witnessRegion b (8*r) (mul_pos (by norm_num : (0:ℝ)<2) hr)) r ref

theorem material_forward_scale (dq : Admission.IsReferenceExtendible Dq cfg) (dr : Admission.IsReferenceExtendible Dr cfg)
    (ρ : QState (VisibleBasis (H:=H) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw (p x))) (hρ : ρ∈Σ) :
    (materialForward p hp x y γ U buf H hU σ hr hm hsmall sr dr).mapState ρ =
      (materialForward (fun t => (p t).restrictScale hQ hQR) ((Point.continuous_restrictScale hQ hQR).comp hp)
        x y γ U (fun t => restrictedBuffer (p t) hQ hQR (buf t)) H hU σ hr hm hsmall sq dq).mapState ρ := by
  let z := (toOriginal (H:=H) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw (p x)).mapState ρ
  have hz : z∈states Dr ∅ hr hw ref (p x) := by
    change (fromOriginal (H:=H) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw (p x)).mapState ((toOriginal _ _ _ _).mapState ρ)∈TameSelectedStateFamily.rawStateSet Dr (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw ∅ hr ref (by linarith) (p x)
    rw [fromOriginal_toOriginal]
    rw [TameSelectedStateFamily.rawStateSet_empty]
    exact hρ
  let path := γ.map (continuous_materialHost hp x buf)
  have h := buffered_transport_scale (p x) hQ hQR hU σ ∅ isClopen_empty hr hm hsmall sq sr path dq dr ⟨z,hz⟩
  simpa only [materialForward,QChannel.mapState_comp] using!
    congrArg (fromOriginal (H:=H) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw (p y)).mapState h

end ExtendibilityPaper.SectionNine.GeometricCollar
