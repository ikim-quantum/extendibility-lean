import ExtendibilityPaper.Quantum.RoundBallStateFamily
import ExtendibilityPaper.Quantum.PatchReplacement
import ExtendibilityPaper.Quantum.Ancilla

/-!
# Correlated exterior systems for literal round-ball state families

Each visible joint state has one positive joint outer witness, whose physical
marginal satisfies the local reference constraints. All readouts tensor the
previously defined physical channel with the exterior identity.
-/

noncomputable section
namespace ExtendibilityPaper.RoundBallStateFamily

open Geometry
universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)} {dataR : ℝ}
variable (data : BallDataOn H U dataR) (A : Type*) [Fintype A] [DecidableEq A]

def witnessSetWithAncilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (A × WitnessBasis H center S r hr hrS) :=
  {σ | (QChannel.traceLeft A (WitnessBasis H center S r hr hrS)).mapState σ ∈
    witnessSet data center S r hr hrS hrR}

def rawSetWithAncilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (A × VisibleBasis H center S r hr hrS) :=
  visibleStates (witnessSetWithAncilla data A center S r hr hrS hrR)
    ((visibleReadout center S r hr hrS).ancilla A)

def stateSetWithAncilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (A × OriginalBasis H center S (hr.trans_le hrS)) :=
  {ρ | ((fromOriginal H center S r hr hrS).ancilla A).mapState ρ ∈
    rawSetWithAncilla data A center S r hr hrS hrR}

theorem toOriginal_fromOriginal_ancilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S)
    (ρ : QState (A × OriginalBasis H center S (hr.trans_le hrS))) :
    ((toOriginal H center S r hr hrS).ancilla A).mapState
      (((fromOriginal H center S r hr hrS).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (FiniteSystem.reindex_inverse_apply (originalBasisEquiv H center S r hr hrS).symm
      (Matrix.bipartiteBlock ρ.val i j)) x) y

theorem fromOriginal_toOriginal_ancilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (ρ : QState (A × VisibleBasis H center S r hr hrS)) :
    ((fromOriginal H center S r hr hrS).ancilla A).mapState
      (((toOriginal H center S r hr hrS).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (FiniteSystem.reindex_inverse_apply (originalBasisEquiv H center S r hr hrS)
      (Matrix.bipartiteBlock ρ.val i j)) x) y

theorem mem_stateSetWithAncilla_iff (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (ρ : QState (A × OriginalBasis H center S (hr.trans_le hrS))) :
    ρ ∈ stateSetWithAncilla data A center S r hr hrS hrR ↔
      ∃ σ : QState (A × WitnessBasis H center S r hr hrS),
        σ ∈ witnessSetWithAncilla data A center S r hr hrS hrR ∧
        ((witnessReadout center S r hr hrS).ancilla A).mapState σ = ρ := by
  change (∃ σ, σ ∈ witnessSetWithAncilla data A center S r hr hrS hrR ∧
    ((visibleReadout center S r hr hrS).ancilla A).mapState σ =
      ((fromOriginal H center S r hr hrS).ancilla A).mapState ρ) ↔ _
  constructor
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [witnessReadout, QChannel.mapState_ancilla_comp, he, toOriginal_fromOriginal_ancilla]
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [← he, witnessReadout, QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]

def coordinateIsoWithAncilla (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    ChannelIso (rawSetWithAncilla data A center S r hr hrS hrR)
      (stateSetWithAncilla data A center S r hr hrS hrR) where
  forward := (toOriginal H center S r hr hrS).ancilla A
  backward := (fromOriginal H center S r hr hrS).ancilla A
  forward_mem ρ hρ := by
    change ((fromOriginal H center S r hr hrS).ancilla A).mapState
      (((toOriginal H center S r hr hrS).ancilla A).mapState ρ) ∈
        rawSetWithAncilla data A center S r hr hrS hrR
    simpa only [fromOriginal_toOriginal_ancilla] using hρ
  backward_mem _ hρ := hρ
  backward_forward := fun ρ _ => fromOriginal_toOriginal_ancilla A center S r hr hrS ρ
  forward_backward := fun ρ _ => toOriginal_fromOriginal_ancilla A center S r hr hrS ρ

theorem physical_marginal_mem (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (ρ : QState (A × OriginalBasis H center S (hr.trans_le hrS)))
    (hρ : ρ ∈ stateSetWithAncilla data A center S r hr hrS hrR) :
    (QChannel.traceLeft A (OriginalBasis H center S (hr.trans_le hrS))).mapState ρ ∈
      stateSet data center S r hr hrS hrR := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_stateSetWithAncilla_iff data A center S r hr hrS hrR ρ).mp hρ
  apply (mem_stateSet_iff data center S r hr hrS hrR _).mpr
  refine ⟨(QChannel.traceLeft A (WitnessBasis H center S r hr hrS)).mapState σ,hσ,?_⟩
  apply QState.ext
  exact (FiniteSystem.ancilla_traceLeft (witnessReadout center S r hr hrS) σ.val).symm

end ExtendibilityPaper.RoundBallStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.RoundBallStateFamily.toOriginal_fromOriginal_ancilla,
      ``ExtendibilityPaper.RoundBallStateFamily.fromOriginal_toOriginal_ancilla,
      ``ExtendibilityPaper.RoundBallStateFamily.mem_stateSetWithAncilla_iff,
      ``ExtendibilityPaper.RoundBallStateFamily.coordinateIsoWithAncilla,
      ``ExtendibilityPaper.RoundBallStateFamily.physical_marginal_mem] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
