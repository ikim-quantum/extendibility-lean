import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollarUniqueness
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout

/-!
# Comparing an annular state with its actual finite reference

The finite reference supplies its own positive selected witness. Equality
on the complete joint physical collar then forces equality on the annulus.
For a subannulus read from an immersed host, its witness comes from the
host's actual positive witness. Geometric embeddings, a buffered path and
the terminal admitted circuit are retained explicitly.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FiniteAnnulusAgreement
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints WorkingCollar
universe u v w uA z
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ) (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U}
variable {C : Geometry.Circuit (Completion b (8*r))}
variable (hC : C.Transforms (original b (8*r) '' (Region.collar F q.val).region) (visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance (workingSource H q.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale))
  (U:=U) (R:=R) (selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
variable (γ : Path p q)
variable (hW : InjOn (workingSource H p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale)).map
  (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hWU : (workingSource H p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale)).map ''
  selectedWitnessRegion b (8*r) fixed (2*r) ⊆ U)
include hmicro hsmall hdata hC hp γ

/-- The original finite density constructs the comparison state; no
information-convex membership for that reference is assumed. -/
theorem state_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis U hU))
    (hm : (QChannel.traceLeft A _).mapState ρphys = σ)
    (ρ : QState (A × OriginalBasis (H:=H) p.val.val))
    (hρ : ρ ∈ statesA (BallDataOn.ofFiniteState (R:=R) hU σ) fixed hr (MainScales.constants_working_width_lt hr hscale) (MainScales.constants_reference_le_data hr hscale) p.val.val A)
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) F p.val).ancilla A).mapState ρ =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
        (PhysicalFixedCollarReference.physicalRegion_subset F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hWU)).ancilla A).mapState ρphys) :
    ρ = ((FiniteSelectedReference.channel p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hU hW hWU).ancilla A).mapState ρphys := by
  apply PhysicalFixedCollarUniqueness.readout_injOn_along_path
    F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hmicro hsmall hscale hdata hC hp γ A hρ
  · exact FiniteSelectedReference.channel_mem_stateSetWithAncilla
      p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hU hW hWU σ hr (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A ρphys hm
  · rw [hfixed]
    unfold PhysicalFixedCollarUniqueness.readout
    rw [QChannel.mapState_ancilla_comp]
    exact (PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state
      F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hU hW hWU A ρphys).symm

variable {P : Type z} [TopologicalSpace P] [CompactSpace P]
variable {t : Source H P}
variable (e : SourceEmbedding (workingSource H p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale)) t)
variable (he : IsEmbedding e.map)
include he

/-- The immersed host supplies the subannulus witness, while the actual
finite physical density supplies the other witness. Equality of their full
joint physical collars is sufficient for equality on the whole subannulus. -/
theorem subsource_eq_finite_reference {V W : Set P}
    (hVW : V⊆W) (hV : e.map '' visibleRegion b (8*r) ⊆ V)
    (hhost : e.map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆ W)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis U hU))
    (hm : (QChannel.traceLeft A _).mapState ρphys = σ)
    (ρ : QState (A × t.RegionBasis V))
    (hρ : ρ ∈ (constraints t (BallDataOn.ofFiniteState (R:=R) hU σ) W r (MainScales.constants_reference_le_data hr hscale)).informationConvexWithAncilla A
      (t.regionSites_mono hVW))
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) F p.val).ancilla A).mapState
        (((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
        (PhysicalFixedCollarReference.physicalRegion_subset F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hWU)).ancilla A).mapState ρphys) :
    ((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ =
      ((FiniteSelectedReference.channel p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hU hW hWU).ancilla A).mapState ρphys := by
  apply state_eq_finite_reference F hU σ hr hmicro hsmall hscale hdata hC hp γ hW hWU A ρphys hm _ _ hfixed
  exact SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla
    e fixed he (BallDataOn.ofFiniteState (R:=R) hU σ) hV hVW hhost hr (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A ρ hρ

end ExtendibilityPaper.FiniteAnnulusAgreement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteAnnulusAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusAgreement.subsource_eq_finite_reference] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
