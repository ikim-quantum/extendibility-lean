import ExtendibilityPaper.Quantum.PhysicalFixedCollar
import ExtendibilityPaper.Quantum.FixedAnnulusBufferedUniqueness

/-!
# Annulus uniqueness from the literal physical fixed collar

The fixed subsystem is indexed by physical sites in the full closed collar.
The recovery channel is chosen before the spectator. Its existence is derived
from local extendibility and the admitted terminal circuit, whose geometric
construction remains an explicit input to this general annulus theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.PhysicalFixedCollarUniqueness
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed)

/-- Literal physical coordinates for the complete joint fixed-collar readout. -/
def readout (p : Region F) :
    QChannel (OriginalBasis (H:=H) p.val) (PhysicalFixedCollar.PhysicalBasis H F) :=
  (PhysicalFixedCollar.toPhysical H F).comp (TameRelativeStateFamily.readout H F p)

/-- Changing to physical labels loses no information, including correlations
with a spectator. -/
theorem readout_eq_iff (p : Region F) (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ σ : QState (A × OriginalBasis (H:=H) p.val)) :
    ((readout (H:=H) F p).ancilla A).mapState ρ =
        ((readout (H:=H) F p).ancilla A).mapState σ ↔
      ((TameRelativeStateFamily.readout H F p).ancilla A).mapState ρ =
        ((TameRelativeStateFamily.readout H F p).ancilla A).mapState σ := by
  simp only [readout,QChannel.mapState_ancilla_comp]
  constructor
  · intro h
    have hh := congrArg ((PhysicalFixedCollar.fromPhysical H F).ancilla A).mapState h
    simpa only [PhysicalFixedCollar.fromPhysical_toPhysical] using hh
  · exact congrArg ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState

variable (data : BallDataOn H U R)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U}
variable {C : Geometry.Circuit (WorkingCollar.Completion b (8*r))}
variable (hC : C.Transforms
  (WorkingCollar.original b (8*r) '' (Region.collar F q.val).region)
  (WorkingCollar.visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H q.val.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale))
  (U:=U) (R:=R) (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
include hmicro hsmall hdata hC hp

/-- One physical collar-to-annulus channel works for every admissible joint
state and every finite spectator. -/
theorem exists_recovery_along_path (γ : Path p q) :
    ∃ Φ : QChannel (PhysicalFixedCollar.PhysicalBasis H F) (OriginalBasis (H:=H) p.val.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ statesA data fixed hr (MainScales.constants_working_width_lt hr hscale)
          (MainScales.constants_reference_le_data hr hscale) p.val.val A,
          (Φ.ancilla A).mapState (((readout (H:=H) F p.val).ancilla A).mapState ρ) = ρ := by
  obtain ⟨Φ,hΦ⟩ := FixedAnnulusBufferedUniqueness.exists_recovery_along_path
    F data hr hmicro hsmall hscale hdata hC hp γ
  refine ⟨Φ.comp (PhysicalFixedCollar.fromPhysical H F),?_⟩
  intro A _ _ ρ hρ
  simp only [readout,QChannel.mapState_ancilla_comp,PhysicalFixedCollar.fromPhysical_toPhysical]
  exact hΦ A ρ hρ

theorem readout_injOn_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((readout (H:=H) F p.val).ancilla A).mapState
      (statesA data fixed hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p.val.val A) := by
  intro ρ hρ σ hσ heq
  exact FixedAnnulusBufferedUniqueness.fixed_readout_injOn_along_path
    F data hr hmicro hsmall hscale hdata hC hp γ A hρ hσ
      ((readout_eq_iff F p.val A ρ σ).mp heq)

end ExtendibilityPaper.PhysicalFixedCollarUniqueness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PhysicalFixedCollarUniqueness.readout_eq_iff,
      ``ExtendibilityPaper.PhysicalFixedCollarUniqueness.exists_recovery_along_path,
      ``ExtendibilityPaper.PhysicalFixedCollarUniqueness.readout_injOn_along_path] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
