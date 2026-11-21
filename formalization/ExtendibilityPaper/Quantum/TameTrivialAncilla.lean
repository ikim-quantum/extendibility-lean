import ExtendibilityPaper.Quantum.TameStateFamilyAncilla

/-!
# Removing a trivial spectator without changing the physical channels

The one-dimensional spectator is inserted by a reversible basis relabeling.
An all-spectator preservation or inverse theorem therefore yields the ordinary
theorem for exactly the physical channel already selected.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper

namespace QChannel

universe uA uB uS
variable {A : Type uA} {B : Type uB}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Insert a one-dimensional spectator by a literal tensor-coordinate relabeling. -/
def addTrivialAncilla (A : Type uA) [Fintype A] [DecidableEq A] :
    QChannel A (PUnit.{uS+1} × A) :=
  reindex (Equiv.punitProd A).symm

theorem traceLeft_addTrivialAncilla (X : Operator A) :
    (traceLeft PUnit.{uS+1} A).toLinearMap
      ((addTrivialAncilla A).toLinearMap X) = X := by
  ext x y
  simp [traceLeft_apply, Matrix.partialTraceLeft, addTrivialAncilla, reindex,
    Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

theorem addTrivialAncilla_traceLeft (X : Operator (PUnit.{uS+1} × A)) :
    (addTrivialAncilla A).toLinearMap
      ((traceLeft PUnit.{uS+1} A).toLinearMap X) = X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i
  cases j
  simp [traceLeft_apply, Matrix.partialTraceLeft, addTrivialAncilla, reindex,
    Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

theorem ancilla_addTrivialAncilla (Φ : QChannel A B) (X : Operator A) :
    (Φ.ancilla PUnit.{uS+1}).toLinearMap ((addTrivialAncilla A).toLinearMap X) =
      (addTrivialAncilla B).toLinearMap (Φ.toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

theorem traceLeft_ancilla (Φ : QChannel A B) (X : Operator (PUnit.{uS+1} × A)) :
    (traceLeft PUnit.{uS+1} B).toLinearMap ((Φ.ancilla PUnit).toLinearMap X) =
      Φ.toLinearMap ((traceLeft PUnit A).toLinearMap X) := by
  simp only [traceLeft_apply]
  exact FiniteSystem.ancilla_traceLeft Φ X

@[simp] theorem traceLeft_addTrivialAncilla_state (ρ : QState A) :
    (traceLeft PUnit.{uS+1} A).mapState ((addTrivialAncilla A).mapState ρ) = ρ := by
  apply QState.ext
  exact traceLeft_addTrivialAncilla ρ.val

@[simp] theorem addTrivialAncilla_traceLeft_state (ρ : QState (PUnit.{uS+1} × A)) :
    (addTrivialAncilla A).mapState ((traceLeft PUnit A).mapState ρ) = ρ := by
  apply QState.ext
  exact addTrivialAncilla_traceLeft ρ.val

theorem ancilla_addTrivialAncilla_state (Φ : QChannel A B) (ρ : QState A) :
    (Φ.ancilla PUnit.{uS+1}).mapState ((addTrivialAncilla A).mapState ρ) =
      (addTrivialAncilla B).mapState (Φ.mapState ρ) := by
  apply QState.ext
  exact ancilla_addTrivialAncilla Φ ρ.val

theorem traceLeft_ancilla_state (Φ : QChannel A B) (ρ : QState (PUnit.{uS+1} × A)) :
    (traceLeft PUnit.{uS+1} B).mapState ((Φ.ancilla PUnit).mapState ρ) =
      Φ.mapState ((traceLeft PUnit A).mapState ρ) := by
  apply QState.ext
  exact traceLeft_ancilla Φ ρ.val

theorem addTrivialAncilla_mapState_injective :
    Function.Injective (addTrivialAncilla A : QChannel A (PUnit.{uS+1} × A)).mapState :=
  Function.LeftInverse.injective traceLeft_addTrivialAncilla_state

/-- Preservation descends to the very same physical channel. -/
theorem mapsTo_of_trivialAncilla {S : StateSet A} {T : StateSet B}
    {S₁ : StateSet (PUnit.{uS+1} × A)} {T₁ : StateSet (PUnit.{uS+1} × B)}
    (Φ : QChannel A B)
    (hS : ∀ ρ, ρ ∈ S ↔ (addTrivialAncilla A).mapState ρ ∈ S₁)
    (hT : ∀ ρ, ρ ∈ T ↔ (addTrivialAncilla B).mapState ρ ∈ T₁)
    (hΦ : MapsTo (Φ.ancilla PUnit).mapState S₁ T₁) : MapsTo Φ.mapState S T := by
  intro ρ hρ
  apply (hT _).mpr
  rw [← ancilla_addTrivialAncilla_state]
  exact hΦ ((hS ρ).mp hρ)

/-- An inverse identity descends without modifying either channel. -/
theorem inverseOn_of_trivialAncilla {S : StateSet A}
    {S₁ : StateSet (PUnit.{uS+1} × A)} (Φ : QChannel A B) (Ψ : QChannel B A)
    (hS : ∀ ρ, ρ ∈ S ↔ (addTrivialAncilla A).mapState ρ ∈ S₁)
    (hInv : ∀ ρ ∈ S₁, (Ψ.ancilla PUnit).mapState ((Φ.ancilla PUnit).mapState ρ) = ρ) :
    ∀ ρ ∈ S, Ψ.mapState (Φ.mapState ρ) = ρ := by
  intro ρ hρ
  have h := hInv _ ((hS ρ).mp hρ)
  rw [ancilla_addTrivialAncilla_state, ancilla_addTrivialAncilla_state] at h
  have h' := congrArg (traceLeft PUnit.{uS+1} A).mapState h
  simpa only [traceLeft_addTrivialAncilla_state] using h'

end QChannel

namespace ChannelIso

universe uA uB uS
variable {A : Type uA} {B : Type uB}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Ordinary isomorphism with the same preselected physical CPTP representatives. -/
def ofTrivialAncilla {S : StateSet A} {T : StateSet B}
    {S₁ : StateSet (PUnit.{uS+1} × A)} {T₁ : StateSet (PUnit.{uS+1} × B)}
    (Φ : QChannel A B) (Ψ : QChannel B A)
    (hS : ∀ ρ, ρ ∈ S ↔ (QChannel.addTrivialAncilla A).mapState ρ ∈ S₁)
    (hT : ∀ ρ, ρ ∈ T ↔ (QChannel.addTrivialAncilla B).mapState ρ ∈ T₁)
    (hΦ : MapsTo (Φ.ancilla PUnit).mapState S₁ T₁)
    (hΨ : MapsTo (Ψ.ancilla PUnit).mapState T₁ S₁)
    (hInv : ∀ ρ ∈ S₁, (Ψ.ancilla PUnit).mapState ((Φ.ancilla PUnit).mapState ρ) = ρ)
    (hInv' : ∀ ρ ∈ T₁, (Φ.ancilla PUnit).mapState ((Ψ.ancilla PUnit).mapState ρ) = ρ) :
    ChannelIso S T where
  forward := Φ
  backward := Ψ
  forward_mem := fun _ hρ => QChannel.mapsTo_of_trivialAncilla Φ hS hT hΦ hρ
  backward_mem := fun _ hρ => QChannel.mapsTo_of_trivialAncilla Ψ hT hS hΨ hρ
  backward_forward := QChannel.inverseOn_of_trivialAncilla Φ Ψ hS hInv
  forward_backward := QChannel.inverseOn_of_trivialAncilla Ψ Φ hT hInv'

end ChannelIso

namespace TameStateFamily
open Geometry Geometry.TameParameterSpace

universe u v w uS
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)

/-- Inserting a trivial spectator exactly preserves the actual full-witness IC. -/
theorem mem_stateSet_iff_trivialAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : 2*r < a) (p : Point b R) (ρ : QState (OriginalBasis (H := H) p)) :
    ρ ∈ stateSet data a ha haR hr hrR hw p ↔
      (QChannel.addTrivialAncilla _).mapState ρ ∈
        stateSetWithAncilla data a ha haR PUnit.{uS+1} hr hrR hw p := by
  constructor
  · intro hρ
    obtain ⟨σ,hσ,he⟩ := (mem_stateSet_iff data a ha haR hr hrR hw p ρ).mp hρ
    apply (mem_stateSetWithAncilla_iff data a ha haR PUnit hr hrR hw p _).mpr
    refine ⟨(QChannel.addTrivialAncilla _).mapState σ, ?_, ?_⟩
    · change (QChannel.traceLeft PUnit _).mapState
        ((QChannel.addTrivialAncilla _).mapState σ) ∈ witnessSet data a ha haR r hrR p
      simpa only [QChannel.traceLeft_addTrivialAncilla_state] using hσ
    · rw [QChannel.ancilla_addTrivialAncilla_state, he]
  · intro hρ
    have h := physical_marginal_mem data a ha haR PUnit hr hrR hw p _ hρ
    simpa only [QChannel.traceLeft_addTrivialAncilla_state] using h

/-- Every state with a trivial spectator is the relabeling of its physical marginal. -/
theorem mem_stateSetWithTrivialAncilla_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : 2*r < a) (p : Point b R)
    (ρ : QState (PUnit.{uS+1} × OriginalBasis (H := H) p)) :
    ρ ∈ stateSetWithAncilla data a ha haR PUnit hr hrR hw p ↔
      (QChannel.traceLeft PUnit _).mapState ρ ∈ stateSet data a ha haR hr hrR hw p := by
  rw [mem_stateSet_iff_trivialAncilla data a ha haR hr hrR hw p]
  rw [QChannel.addTrivialAncilla_traceLeft_state]

end TameStateFamily
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.QChannel.addTrivialAncilla,
      ``ExtendibilityPaper.QChannel.traceLeft_addTrivialAncilla,
      ``ExtendibilityPaper.QChannel.addTrivialAncilla_traceLeft,
      ``ExtendibilityPaper.QChannel.ancilla_addTrivialAncilla,
      ``ExtendibilityPaper.QChannel.traceLeft_ancilla,
      ``ExtendibilityPaper.QChannel.mapsTo_of_trivialAncilla,
      ``ExtendibilityPaper.QChannel.inverseOn_of_trivialAncilla,
      ``ExtendibilityPaper.ChannelIso.ofTrivialAncilla,
      ``ExtendibilityPaper.TameStateFamily.mem_stateSet_iff_trivialAncilla,
      ``ExtendibilityPaper.TameStateFamily.mem_stateSetWithTrivialAncilla_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
