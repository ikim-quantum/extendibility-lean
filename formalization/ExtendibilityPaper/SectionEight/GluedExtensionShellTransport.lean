import ExtendibilityPaper.SectionEight.GluedExtensionShellAdapter
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla

/-! Naturality of a physical shell channel under embedding and endpoint erasure. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set FiniteSystem MarkovTensor ImmersedConstraints
namespace ShellReadout
variable {E P X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace X] [CompactSpace P] [CompactSpace X]
  {s : Source H P} {t : Source H X} {U : Set E} {R r : ℝ}
  {I O T : Set P} (e : SourceEmbedding s t)

def transport (Φ : QChannel (s.RegionBasis I) (s.RegionBasis O)) :
    QChannel (t.RegionBasis (e.map '' I)) (t.RegionBasis (e.map '' O)) :=
  (e.toTarget O).comp (Φ.comp (e.fromTarget I))

theorem transport_realizes (he : Topology.IsEmbedding e.map) (data : BallDataOn H U R) (hr : r ≤ R)
    (hi : I ⊆ T) (ho : O ⊆ T) (Φ : QChannel (s.RegionBasis I) (s.RegionBasis O))
    (Z : Type*) [Fintype Z] [DecidableEq Z]
    (hΦ : Realizes ((constraints s data T r hr).witnessStatesWithAncilla Z)
      ((s.restriction hi).ancilla Z) ((s.restriction ho).ancilla Z) (Φ.ancilla Z)) :
    Realizes ((constraints t data (e.map '' T) r hr).witnessStatesWithAncilla Z)
      ((t.restriction (image_mono hi)).ancilla Z) ((t.restriction (image_mono ho)).ancilla Z)
      ((transport e Φ).ancilla Z) := by
  intro θ hθ
  obtain hh := hΦ _ ((e.witnessStatesWithAncilla_fromTarget_iff he data T hr Z θ).mp hθ)
  rw [e.restriction_fromTarget_ancilla_state hi,e.restriction_fromTarget_ancilla_state ho] at hh
  simpa only [transport,QChannel.mapState_ancilla_comp,e.toTarget_fromTarget_ancilla_state] using
    congrArg ((e.toTarget O).ancilla Z).mapState hh

section Endpoints
variable {Ω : Type*} [DecidableEq Ω] {K : Ω → Type*} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  {B Iₛ Xₛ Oₛ Tₛ : Finset Ω}

def narrow (hB : B = Iₛ) (hX : Xₛ ⊆ Oₛ) (Φ : QChannel (Basis K Iₛ) (Basis K Oₛ)) :
    QChannel (Basis K B) (Basis K Xₛ) :=
  (restriction hX).comp (Φ.comp (QChannel.reindex (basisCast hB)))

theorem narrow_realizes (hB : B = Iₛ) (hX : Xₛ ⊆ Oₛ) (hi : Iₛ ⊆ Tₛ) (ho : Oₛ ⊆ Tₛ)
    (Φ : QChannel (Basis K Iₛ) (Basis K Oₛ)) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (θ : QState (Z × Basis K Tₛ)) (hh : (Φ.ancilla Z).mapState (((restriction hi).ancilla Z).mapState θ)
      = ((restriction ho).ancilla Z).mapState θ) :
    ((narrow hB hX Φ).ancilla Z).mapState (((restriction (hB ▸ hi : B ⊆ Tₛ)).ancilla Z).mapState θ)
      = ((restriction (hX.trans ho)).ancilla Z).mapState θ := by
  subst B
  simp only [narrow,QChannel.mapState_ancilla_comp]
  change ((restriction hX).ancilla Z).mapState ((Φ.ancilla Z).mapState
    (((restriction hi).ancilla Z).mapState θ)) = _
  rw [hh,restriction_comp_ancilla_state]
end Endpoints
end ShellReadout
end ExtendibilityPaper.SectionEight
