import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollarUniqueness
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout

/-!
# Annular comparison with a reference in a smaller physical window

The physical reference lives on V inside the larger local-data domain U.
It supplies its own positive selected witness. Equality
on the complete joint physical collar then forces equality on the annulus.
For a subannulus read from an immersed host, its witness comes from the
host's actual positive witness. Geometric embeddings, a buffered path and
the terminal admitted circuit are retained explicitly.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FiniteAnnulusWindowAgreement
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints WorkingCollar
universe u v w uA z
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (F : Reference b R fixed) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U)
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
variable (hWV : (workingSource H p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale)).map ''
  selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)
include hmicro hsmall hdata hC hp γ

/-- The original finite density constructs the comparison state; no
information-convex membership for that reference is assumed. -/
theorem state_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρphys = (H.restriction hV hU hVU).mapState σ)
    (ρ : QState (A × OriginalBasis (H:=H) p.val.val))
    (hρ : ρ ∈ statesA (BallDataOn.ofFiniteState (R:=R) hU σ) fixed hr (MainScales.constants_working_width_lt hr hscale) (MainScales.constants_reference_le_data hr hscale) p.val.val A)
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) F p.val).ancilla A).mapState ρ =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hWV)).ancilla A).mapState ρphys) :
    ρ = ((FiniteSelectedReference.channel p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hV hW hWV).ancilla A).mapState ρphys := by
  apply PhysicalFixedCollarUniqueness.readout_injOn_along_path
    F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hmicro hsmall hscale hdata hC hp γ A hρ
  · exact FiniteSelectedReferenceWindow.channel_mem_stateSetWithAncilla
      p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hU hV hVU hW hWV σ hr (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A ρphys hm
  · rw [hfixed]
    unfold PhysicalFixedCollarUniqueness.readout
    rw [QChannel.mapState_ancilla_comp]
    exact (PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state
      F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hV hW hWV A ρphys).symm

variable {P : Type z} [TopologicalSpace P] [CompactSpace P]
variable {t : Source H P}
variable (e : SourceEmbedding (workingSource H p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale)) t)
variable (he : IsEmbedding e.map)
include he

/-- The immersed host supplies the subannulus witness, while the actual
finite physical density supplies the other witness. Equality of their full
joint physical collars is sufficient for equality on the whole subannulus. -/
theorem subsource_eq_finite_reference {J W : Set P}
    (hJW : J⊆W) (hJ : e.map '' visibleRegion b (8*r) ⊆ J)
    (hhost : e.map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆ W)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρphys = (H.restriction hV hU hVU).mapState σ)
    (ρ : QState (A × t.RegionBasis J))
    (hρ : ρ ∈ (constraints t (BallDataOn.ofFiniteState (R:=R) hU σ) W r (MainScales.constants_reference_le_data hr hscale)).informationConvexWithAncilla A
      (t.regionSites_mono hJW))
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) F p.val).ancilla A).mapState
        (((SelectedSubsourceReadout.channel e hJ).ancilla A).mapState ρ) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F p.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) r hWV)).ancilla A).mapState ρphys) :
    ((SelectedSubsourceReadout.channel e hJ).ancilla A).mapState ρ =
      ((FiniteSelectedReference.channel p.val.val (8*r) (mul_nonneg (by norm_num : (0:ℝ)≤8) hr.le) (MainScales.constants_working_width_lt hr hscale) fixed r hV hW hWV).ancilla A).mapState ρphys := by
  apply state_eq_finite_reference F hU σ hV hVU hr hmicro hsmall hscale hdata hC hp γ hW hWV A ρphys hm _ _ hfixed
  exact SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla
    e fixed he (BallDataOn.ofFiniteState (R:=R) hU σ) hJ hJW hhost hr (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A ρ hρ

end ExtendibilityPaper.FiniteAnnulusWindowAgreement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteAnnulusWindowAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusWindowAgreement.subsource_eq_finite_reference] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
