import ExtendibilityPaper.Quantum.ImmersedBranchConstraints
import ExtendibilityPaper.Quantum.ImmersedBranchReadout
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Quantum.PatchCircuitLayer

/-!
# Recovery gates on individual immersed branches

Physical extendibility of the original ball data supplies a channel. Its
input and output tensor coordinates are then relabeled to the selected
source branch. The reference and partial-trace identities are proved, so
this gives recovery on the actual branch constraint rather than a separately
assumed quantum certificate. The chosen channel has no spectator argument.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem FiniteLocalAxioms

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R}

namespace BallSection

variable {center : E}

/-- The inverse change of coordinates also commutes with genuine partial traces. -/
theorem pullFromPhysical_restriction (b : BallSection s center r) (t u : Finset H.Site)
    (ht : t ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hu : u ⊆ H.regionSites (Metric.ball center r) Metric.isBounded_ball) (htu : t ⊆ u)
    (X : Operator (Basis H.siteBasis u)) :
    (restriction (H := s.localBasis) (b.pullSites_mono htu)).toLinearMap
      ((b.pullFromPhysical u hu).toLinearMap X) =
    (b.pullFromPhysical t ht).toLinearMap
      ((restriction (H := H.siteBasis) htu).toLinearMap X) := by
  apply reindex_injective (b.pullBasisEquiv t ht)
  change (b.pullToPhysical t ht).toLinearMap
      ((restriction (H := s.localBasis) (b.pullSites_mono htu)).toLinearMap
        ((b.pullFromPhysical u hu).toLinearMap X)) = _
  rw [b.pullToPhysical_restriction t u ht hu htu]
  exact congrArg (restriction (H := H.siteBasis) htu).toLinearMap
      (reindex_inverse_apply (b.pullBasisEquiv u hu) X) |>.trans
        (reindex_inverse_apply (b.pullBasisEquiv t ht)
          ((restriction (H := H.siteBasis) htu).toLinearMap X)).symm

end BallSection

namespace ConfigurationFamily

variable {Λ : Set (Configuration H.Site)} {ι : Type*}
variable (F : ConfigurationFamily s data W r Λ ι)

/-- The actual partial trace of the branch reference is the pullback of the
full BCDE marginal supplied by the original admitted physical data ball. -/
theorem reference_eq_pullFromPhysical (hr : r ≤ R) (i : ι) :
    F.reference hr i =
      ((F.query i).branch.pullFromPhysical (F.configuration i).support (F.enclosed i)).mapState
        (data.finiteMarginal (F.configuration i).support (F.query i).center
          (F.query i).data_admitted ((F.enclosed i).trans
            (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
              (Metric.ball_subset_ball hr)))) :=
  (F.query i).branch.reference_restriction_eq_pullFromPhysical
    (F.configuration i).support (F.enclosed i) data hr (F.query i).data_admitted

/-- Raw physical extendibility provides the exact recovery required by the
occurrence constraint, including discarded and spectator factors. -/
theorem reference_recoverable (hr : r ≤ R) (hdata : data.IsExtendible Λ) (i : ι) :
    LocallyRecoverable (F.reference hr i)
      (restriction (H := s.localBasis)
        ((F.query i).branch.pullSites_mono (F.configuration i).input_subset))
      (restriction (H := s.localBasis)
        ((F.query i).branch.pullSites_mono (F.configuration i).output_subset)) := by
  let b := (F.query i).branch
  let p := F.configuration i
  have hphys := hdata p (F.allowed i) (F.query i).center (F.query i).data_admitted
    ((F.enclosed i).trans (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hr)))
  rw [F.reference_eq_pullFromPhysical hr i]
  exact hphys.relabel_of_naturality
    (b.pullBasisEquiv p.support (F.enclosed i)).symm
    (b.pullBasisEquiv p.input (p.input_subset.trans (F.enclosed i))).symm
    (b.pullBasisEquiv p.output (p.output_subset.trans (F.enclosed i))).symm
    (restriction (H := s.localBasis) (b.pullSites_mono p.input_subset))
    (restriction (H := s.localBasis) (b.pullSites_mono p.output_subset))
    (b.pullFromPhysical_restriction p.input p.support
      (p.input_subset.trans (F.enclosed i)) (F.enclosed i) p.input_subset)
    (b.pullFromPhysical_restriction p.output p.support
      (p.output_subset.trans (F.enclosed i)) (F.enclosed i) p.output_subset)

/-- A physical channel on the occurrence factors, fixed before spectators. -/
def localGate (hr : r ≤ R) (hdata : data.IsExtendible Λ) (i : ι) :
    PatchCircuit.LocalGate (F.constraints hr) where
  query := i
  input := (F.query i).branch.pullSites (F.configuration i).input
  output := (F.query i).branch.pullSites (F.configuration i).output
  input_subset := (F.query i).branch.pullSites_mono (F.configuration i).input_subset
  output_subset := (F.query i).branch.pullSites_mono (F.configuration i).output_subset
  recovery := (F.reference_recoverable hr hdata i).choose
  recovers := (F.reference_recoverable hr hdata i).choose_spec

@[simp] theorem localGate_support (hr : r ≤ R) (hdata : data.IsExtendible Λ) (i : ι) :
    (F.localGate hr hdata i).support = F.patch i := rfl

@[simp] theorem localGate_input (hr : r ≤ R) (hdata : data.IsExtendible Λ) (i : ι) :
    (F.localGate hr hdata i).input = (F.query i).branch.pullSites (F.configuration i).input := rfl

@[simp] theorem localGate_output (hr : r ≤ R) (hdata : data.IsExtendible Λ) (i : ι) :
    (F.localGate hr hdata i).output = (F.query i).branch.pullSites (F.configuration i).output := rfl

end ConfigurationFamily

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullFromPhysical_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_eq_pullFromPhysical,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_recoverable,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.localGate] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
