import ExtendibilityPaper.SectionNine.BridgeTransportScaleGeometry
import ExtendibilityPaper.SectionNine.BridgeTransportScaleStates

/-! The very same macro channel supplies the positive witnesses and all
protected marginals after returning to the original control radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily
open TameSelectedMacroRecovery TameSelectedNearbyChannel TameSelectedStateFamily ImmersedConstraints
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
theorem restore_macro
    (Ψ : QChannel (OriginalBasis (H:=H) (small)) (Host (H:=H) (small) K hr hw))
    (pres : MacroPreserves.{u,v,w,uA} Dq K hrQ (small) Ψ)
    (core : MacroCore.{u,v,w,uA} (small) K Ψ) :
    ∃ Φ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr (hw.trans_le hQR)),
      HEq Ψ Φ ∧ MacroPreserves.{u,v,w,uA} Dr K (hrQ.trans hQR) p Φ ∧ MacroCore.{u,v,w,uA} p K Φ := by
  let L := cut (small) (8*r) K
  let L' := cut p (8*r) K
  have eqL : L=L' := funext (restricted_cut p hQ hQR (by linarith : 0≤8*r) hw K)
  let Channel (X : ℝ → Set (Completion b (8*r))) :=
    QChannel (OriginalBasis (H:=H) p) ((src).RegionBasis (X (3*r)))
  let P (X : ℝ → Set (Completion b (8*r))) (Φ : Channel X) : Prop :=
    (∀ ρ ∈ states Dr K hr (hw.trans_le hQR) (hrQ.trans hQR) p,
        IsConsistentOn (src) Dr (X (3*r)) r (hrQ.trans hQR) (Φ.mapState ρ)) ∧
    (∀ (A : Type uA) [Fintype A] [DecidableEq A], ∀ ρ ∈ statesA Dr K hr (hw.trans_le hQR) (hrQ.trans hQR) p A,
        IsConsistentOn (src) Dr (X (3*r)) r (hrQ.trans hQR)
          ((QChannel.traceLeft A _).mapState ((Φ.ancilla A).mapState ρ))) ∧
    (∀ t, t ≤ -3*r → ∀ (sub : X t⊆X (3*r)) (vis : X t⊆visibleRegion b (8*r)),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × OriginalBasis (H:=H) p)),
        (((src).restriction sub).ancilla A).mapState ((Φ.ancilla A).mapState ρ) =
          ((TameSelectedMacroWitnessReadout.deepReadout p (8*r) (by linarith only [hr]) (hw.trans_le hQR) vis).ancilla A).mapState ρ)
  have h : P L Ψ := by
    refine ⟨fun ρ hρ => ?_,fun A _ _ ρ hρ => ?_,fun t ht _ _ A _ _ ρ => core t ht A ρ⟩
    · rw [←original_states_scale p hQ hQR hU σ K hr hw hrQ buf] at hρ
      exact (buffered_consistency_scale (src) hU σ hr hrQ hQR buf _ _).mp (pres.1 ρ hρ)
    · rw [←original_states_spectator_scale p hQ hQR hU σ K hr hw hrQ buf A] at hρ
      exact (buffered_consistency_scale (src) hU σ hr hrQ hQR buf _ _).mp (pres.2 A ρ hρ)
  have lift {X Y} (e : X=Y) (φ : Channel X) (good : P X φ) :
      ∃ φ' : Channel Y, HEq φ φ' ∧ P Y φ' := by
    subst Y
    exact ⟨φ,HEq.rfl,good⟩
  obtain ⟨Φ,he,h₁,h₂,h₃⟩ := lift eqL Ψ h
  exact ⟨Φ,he,⟨h₁,h₂⟩,fun t ht A _ _ ρ => h₃ t ht _ _ A ρ⟩

end ExtendibilityPaper.SectionNine.GeometricCollar
