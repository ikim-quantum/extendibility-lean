import ExtendibilityPaper.Quantum.TameStateFamily
import ExtendibilityPaper.Quantum.PatchReplacement
import ExtendibilityPaper.Quantum.Ancilla

/-!
# Full correlated witnesses for tame immersed regions

The exterior system is constrained only through its physical marginal.
Coordinates and readouts retain its complete joint density matrix, and are
obtained by tensoring the same physical channel with its identity.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameStateFamily
open Geometry Geometry.TameParameterSpace

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
variable (A : Type*) [Fintype A] [DecidableEq A]

def witnessSetWithAncilla (r : ℝ) (hrR : r ≤ R) (p : Point b R) :
    StateSet (A × WitnessBasis (H := H) a ha haR p r) :=
  {σ | (QChannel.traceLeft A (WitnessBasis a ha haR p r)).mapState σ ∈
    witnessSet data a ha haR r hrR p}

def rawStateSetWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (_hw : 2*r < a)
    (p : Point b R) : StateSet (A × VisibleBasis (H := H) a ha haR p) :=
  visibleStates (witnessSetWithAncilla data a ha haR A r hrR p)
    ((visibleReadout a ha haR hr p).ancilla A)

def stateSetWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) : StateSet (A × OriginalBasis (H := H) p) :=
  {ρ | ((fromOriginal a ha haR p).ancilla A).mapState ρ ∈
    rawStateSetWithAncilla data a ha haR A hr hrR hw p}

theorem toOriginal_fromOriginal_ancilla (p : Point b R)
    (ρ : QState (A × OriginalBasis (H := H) p)) :
    ((toOriginal a ha haR p).ancilla A).mapState
      (((fromOriginal a ha haR p).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨i, x⟩ ⟨j, y⟩
  exact congrFun (congrFun
    (FiniteSystem.reindex_inverse_apply (originalBasisEquiv (H := H) a ha haR p).symm
      (Matrix.bipartiteBlock ρ.val i j)) x) y

theorem fromOriginal_toOriginal_ancilla (p : Point b R)
    (ρ : QState (A × VisibleBasis (H := H) a ha haR p)) :
    ((fromOriginal a ha haR p).ancilla A).mapState
      (((toOriginal a ha haR p).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨i, x⟩ ⟨j, y⟩
  exact congrFun (congrFun
    (FiniteSystem.reindex_inverse_apply (originalBasisEquiv (H := H) a ha haR p)
      (Matrix.bipartiteBlock ρ.val i j)) x) y

/-- One positive joint witness gives exactly the full visible joint state. -/
theorem mem_stateSetWithAncilla_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) (ρ : QState (A × OriginalBasis (H := H) p)) :
    ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hw p ↔
      ∃ σ : QState (A × WitnessBasis (H := H) a ha haR p r),
        σ ∈ witnessSetWithAncilla data a ha haR A r hrR p ∧
        ((witnessReadout a ha haR hr p).ancilla A).mapState σ = ρ := by
  change (∃ σ, σ ∈ witnessSetWithAncilla data a ha haR A r hrR p ∧
    ((visibleReadout a ha haR hr p).ancilla A).mapState σ =
      ((fromOriginal a ha haR p).ancilla A).mapState ρ) ↔ _
  constructor
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    rw [witnessReadout, QChannel.mapState_ancilla_comp, he, toOriginal_fromOriginal_ancilla]
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    rw [← he, witnessReadout, QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]

/-- The very same coordinate channels work for every external finite system. -/
def coordinateIsoWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) :
    ChannelIso (rawStateSetWithAncilla data a ha haR A hr hrR hw p)
      (stateSetWithAncilla data a ha haR A hr hrR hw p) where
  forward := (toOriginal a ha haR p).ancilla A
  backward := (fromOriginal a ha haR p).ancilla A
  forward_mem ρ hρ := by
    change ((fromOriginal a ha haR p).ancilla A).mapState
      (((toOriginal a ha haR p).ancilla A).mapState ρ) ∈
        rawStateSetWithAncilla data a ha haR A hr hrR hw p
    simpa only [fromOriginal_toOriginal_ancilla] using hρ
  backward_mem _ hρ := hρ
  backward_forward := fun ρ _ => fromOriginal_toOriginal_ancilla a ha haR A p ρ
  forward_backward := fun ρ _ => toOriginal_fromOriginal_ancilla a ha haR A p ρ

/-- Discarding the external system returns an ordinary admitted IC state. -/
theorem physical_marginal_mem {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hw p) :
    (QChannel.traceLeft A (OriginalBasis p)).mapState ρ ∈ stateSet data a ha haR hr hrR hw p := by
  obtain ⟨σ, hσ, rfl⟩ := (mem_stateSetWithAncilla_iff data a ha haR A hr hrR hw p ρ).mp hρ
  apply (mem_stateSet_iff data a ha haR hr hrR hw p _).mpr
  refine ⟨(QChannel.traceLeft A (WitnessBasis a ha haR p r)).mapState σ, hσ, ?_⟩
  apply QState.ext
  exact (FiniteSystem.ancilla_traceLeft (witnessReadout a ha haR hr p) σ.val).symm

end ExtendibilityPaper.TameStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameStateFamily.toOriginal_fromOriginal_ancilla,
      ``ExtendibilityPaper.TameStateFamily.fromOriginal_toOriginal_ancilla,
      ``ExtendibilityPaper.TameStateFamily.mem_stateSetWithAncilla_iff,
      ``ExtendibilityPaper.TameStateFamily.coordinateIsoWithAncilla,
      ``ExtendibilityPaper.TameStateFamily.physical_marginal_mem] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
