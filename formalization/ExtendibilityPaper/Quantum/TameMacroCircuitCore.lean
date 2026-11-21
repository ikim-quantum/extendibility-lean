import ExtendibilityPaper.Quantum.TameMacroCircuit
import ExtendibilityPaper.Quantum.TameMacroUntouched

/-!
# The retained tame macro channel preserves its actual deep core

The original geometric data already avoid the depth-three core. Exact
working-collar transfer and the canonical compiler preserve that avoidance.
Consequently this same compiled channel preserves every joint core readout,
on arbitrary operators and beside arbitrary finite spectators. No consistency
of the input density, or replacement of the chosen circuit, is involved.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroCircuit.GeometricData

open Geometry Geometry.TameParameterSpace Geometry.WorkingCollar
open Geometry.MicroRecipe TameStateFamily ImmersedConstraints TameMacroRecovery

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {r micro : ℝ} {hr : 0 < r} {hscale : 256*r ≤ R}
variable (g : GeometricData (H:=H) (U:=U) p r micro hr hscale)

local notation "𝒮" => workingSource H p (8*r) (by linarith) (by linarith)

/-- The transfer of these exact raw gates avoids the actual depth-three cut. -/
theorem transfer_protected_core :
    ∀ L ∈ transfer p r (by linarith) (by linarith) g.raw, ∀ j,
      Disjoint (cut p (8*r) (-3*r)) (L.gate j).support := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  intro L hL j
  obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance hu.some (8*r) (8*r)
    (by linarith) (by linarith) g.raw hL
  exact transferGate_disjoint_cutRegion hu.some (8*r) (8*r)
    (by linarith) (by linarith) (g.protected_core L₀ hL₀ j)

/-- Canonical compilation retains the same protected source core. -/
theorem compile_protected_core (data : BallDataOn H U R) :
    ∀ L ∈ (g.compile data).geometric, ∀ j,
      Disjoint (cut p (8*r) (-3*r)) (L.gate j).support := by
  rw [g.compile_geometric]
  exact g.transfer_protected_core

/-- Every deeper cut is protected by these same compiled gates. -/
theorem compile_protected_cut (data : BallDataOn H U R) {t : ℝ} (ht : t ≤ -3*r) :
    ∀ L ∈ (g.compile data).geometric, ∀ j,
      Disjoint (cut p (8*r) t) (L.gate j).support := by
  intro L hL j
  exact (g.compile_protected_core data L hL j).mono_left (cut_mono p (8*r) ht)

/-- Finite occurrence extraction retains this disjointness, including all
separate source occurrences at overlapping physical positions. -/
theorem compile_finite_protected_core (data : BallDataOn H U R) (hrR : r ≤ R) :
    ∀ L ∈ ((g.compile data).toFiniteCircuit hrR).geometric, ∀ j,
      Disjoint ((𝒮).regionSites (cut p (8*r) (-3*r)) : Set (𝒮).Occurrence)
        (L.gate j).support :=
  (g.compile data).toFiniteCircuit_untouched hrR (g.compile_protected_core data)

/-- Every operator has unchanged readout on a cut deeper than depth three. -/
theorem compile_preserves_cut_operator (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {t : ℝ} (ht : t ≤ -3*r)
    (X : Operator ((𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    ((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ 3*r))).toLinearMap
        (((g.compile data).channel hrR hdata).toLinearMap X) =
      ((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ -2*r))).toLinearMap X :=
  (g.compile data).readout_untouched hrR hdata
    (cut_mono p (8*r) (by linarith)) (cut_mono p (8*r) (by linarith))
    (g.compile_protected_cut data ht) X

/-- The operator identity retains all correlations with an arbitrary spectator. -/
theorem compile_preserves_cut_operator_ancilla (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {t : ℝ} (ht : t ≤ -3*r) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    (((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ 3*r))).ancilla A).toLinearMap
        ((((g.compile data).channel hrR hdata).ancilla A).toLinearMap X) =
      (((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ -2*r))).ancilla A).toLinearMap X :=
  (g.compile data).readout_untouched_ancilla hrR hdata
    (cut_mono p (8*r) (by linarith)) (cut_mono p (8*r) (by linarith))
    (g.compile_protected_cut data ht) A X

/-- Arbitrary input densities have identical spectator-plus-core marginals
before and after this same channel, at any cutoff at most `-3*r`. -/
theorem compile_preserves_cut (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {t : ℝ} (ht : t ≤ -3*r) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    (((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ 3*r))).ancilla A).mapState
        ((((g.compile data).channel hrR hdata).ancilla A).mapState ρ) =
      (((𝒮).restriction (cut_mono p (8*r) (by linarith : t ≤ -2*r))).ancilla A).mapState ρ :=
  QState.ext (g.compile_preserves_cut_operator_ancilla data hrR hdata ht A ρ.val)

/-- The original protected core is preserved on every operator. -/
theorem compile_preserves_core_operator (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (X : Operator ((𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    ((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ 3*r))).toLinearMap
        (((g.compile data).channel hrR hdata).toLinearMap X) =
      ((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ -2*r))).toLinearMap X :=
  g.compile_preserves_cut_operator data hrR hdata le_rfl X

/-- The protected-core operator identity holds uniformly over spectators. -/
theorem compile_preserves_core_operator_ancilla (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    (((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ 3*r))).ancilla A).toLinearMap
        ((((g.compile data).channel hrR hdata).ancilla A).toLinearMap X) =
      (((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ -2*r))).ancilla A).toLinearMap X :=
  g.compile_preserves_cut_operator_ancilla data hrR hdata le_rfl A X

/-- The retained compiled channel fixes the complete joint deep-core density,
with no consistency premise on the supplied positive input state. -/
theorem compile_preserves_core (data : BallDataOn H U R) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (𝒮).RegionBasis (cut p (8*r) (-2*r)))) :
    (((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ 3*r))).ancilla A).mapState
        ((((g.compile data).channel hrR hdata).ancilla A).mapState ρ) =
      (((𝒮).restriction (cut_mono p (8*r) (by linarith : -3*r ≤ -2*r))).ancilla A).mapState ρ :=
  g.compile_preserves_cut data hrR hdata le_rfl A ρ

end ExtendibilityPaper.TameMacroCircuit.GeometricData

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.transfer_protected_core,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_protected_core,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_protected_cut,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_finite_protected_core,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut_operator,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut_operator_ancilla,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core_operator,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core_operator_ancilla,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
