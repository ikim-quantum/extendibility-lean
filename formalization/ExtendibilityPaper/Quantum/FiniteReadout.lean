import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy
import Lean.Util.CollectAxioms

/-!
# Regrouping unused physical factors into the external system

The whole density matrix is changed only by a basis equivalence. This
preserves purity and all correlations, and the retained joint readout is
exactly the physical partial trace beside the original external system.
-/
noncomputable section
namespace ExtendibilityPaper.FiniteSystem
open Matrix
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {V L : Finset Ω}
variable (A : Type*) [Fintype A] [DecidableEq A]

/-- Move the unused physical coordinates into the external system. -/
def regroup (h : L ⊆ V) :
    A × Basis H V ≃ (A × Basis H (V \ L)) × Basis H L where
  toFun p := ((p.1, (split h p.2).2), (split h p.2).1)
  invFun p := (p.1.1, (split h).symm (p.2, p.1.2))
  left_inv p := by simp
  right_inv p := by simp

/-- Reorder the enlarged external factor so that discarding unused spins
retains the entire original spectator–visible joint density. -/
def jointReadoutCoordinates :
    (A × Basis H (V \ L)) × Basis H L ≃ (A × Basis H L) × Basis H (V \ L) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def regroupedReadout :
    QChannel ((A × Basis H (V \ L)) × Basis H L) (A × Basis H L) :=
  (QChannel.traceRight (A × Basis H L) (Basis H (V \ L))).comp
    (QChannel.reindex (jointReadoutCoordinates (H := H) (V := V) (L := L) A))

/-- Regrouping, then discarding the newly external physical factors, is
literally the original partial trace tensored with the spectator identity. -/
theorem regroupedReadout_regroup (h : L ⊆ V) (X : Operator (A × Basis H V)) :
    (regroupedReadout (H := H) (V := V) (L := L) A).toLinearMap
      ((QChannel.reindex (regroup (H := H) A h)).toLinearMap X) =
      ((restriction h).ancilla A).toLinearMap X := by
  ext ⟨a,l⟩ ⟨b,m⟩
  rfl

theorem regroupedReadout_regroup_state (h : L ⊆ V) (ρ : QState (A × Basis H V)) :
    (regroupedReadout (H := H) (V := V) (L := L) A).mapState
      ((QChannel.reindex (regroup (H := H) A h)).mapState ρ) =
      ((restriction h).ancilla A).mapState ρ := by
  apply QState.ext
  exact regroupedReadout_regroup A h ρ.val

/-- The coordinate change preserves purity of the full state. -/
theorem regroup_preserves_purity (h : L ⊆ V) (ρ : QState (A × Basis H V))
    (hρ : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure
      ((QChannel.reindex (regroup (H := H) A h)).mapState ρ) :=
  hρ.relabel (regroup A h)

/-- Inverting the basis equivalence recovers the complete original state. -/
theorem regroup_inverse_state (h : L ⊆ V) (ρ : QState (A × Basis H V)) :
    (QChannel.reindex (regroup (H := H) A h).symm).mapState
      ((QChannel.reindex (regroup (H := H) A h)).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (regroup (H := H) A h).symm ρ.val

end ExtendibilityPaper.FiniteSystem

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.FiniteSystem.regroupedReadout_regroup,
      ``ExtendibilityPaper.FiniteSystem.regroupedReadout_regroup_state,
      ``ExtendibilityPaper.FiniteSystem.regroup_preserves_purity,
      ``ExtendibilityPaper.FiniteSystem.regroup_inverse_state] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
