import ExtendibilityPaper.Quantum.SelectedSubsourceRecoveryAgreement
import ExtendibilityPaper.Quantum.SourceOriginalSubsourceReadout

/-! # Literal source-copy agreement from fixed-collar recovery

The two original sources may have different types. A positive selected host
witness pulls back along the actual completed-source embedding. Recovery
identifies the resulting original readout with its finite reference, and the
geometric copy map then identifies the literal copied physical factors.

The joint reference lives only on the smaller window V. Its physical marginal
is the restriction of the data state on U; no joint extension to U or purity
hypothesis is required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SourceReadoutRecoveryAgreement
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem SourceOccurrenceReadout
universe u v w vX wX uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (F : Reference b R fixed) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V ⊆ U)
variable (hr : 0 < r) (hwide : 8*r < R) (hrR : r ≤ R)
private theorem eight_nonneg {t : ℝ} (h : 0 < t) : 0 ≤ 8*t := by linarith
variable (hrec : TameRelativeStateFamily.HasFixedCollarRecovery.{u,uA}
  F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hwide hrR)
variable (hW : InjOn (workingSource H F.base (8*r) (eight_nonneg hr) hwide).map
  (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hWV : (workingSource H F.base (8*r) (eight_nonneg hr) hwide).map ''
  selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)
variable {MX : Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX : Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {bX : SmoothBoundary d MX NX} (pX : Point bX R) (fixedX : Set NX)
variable {c : ℝ} {hc : 0 ≤ c} {hcR : c < R} (hwX : 2*r < c)
variable (e : SourceEmbedding (workingSource H F.base (8*r) (eight_nonneg hr) hwide)
  (workingSource H pX c hc hcR))
variable (he : IsEmbedding e.map)
variable (hvisible : e.map '' visibleRegion b (8*r) ⊆ visibleRegion bX c)
variable (hwitness : e.map '' selectedWitnessRegion b (8*r) fixed (2*r) ⊆
  selectedWitnessRegion bX c fixedX (2*r))
variable {T : Set (Ambient d)} (j : T → MX)
variable (hj : ∀ x, (originalSource H pX).map (j x) = x.val)
variable (L : Finset H.Site)
variable (hL : ∀ i ∈ L, H.position i ∈ (originalSource H F.base).map '' univ)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : M), F.base.f.map x = H.position i.val →
  SelectedOriginalSubsource.originalMap e x = j ⟨H.position i.val,hT i.val i.property⟩)

include hrec hW he hwitness hmap in
/-- Fixed-collar recovery and actual geometric copy agreement determine
this literal host copy marginal, with the same correlated reference on V. -/
theorem copyReadout_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρphys : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρphys = (H.restriction hV hU hVU).mapState σ)
    (ρX : QState (A × OriginalBasis (H:=H) pX))
    (hρX : ρX ∈ TameSelectedStateFamily.stateSetWithAncilla
      (BallDataOn.ofFiniteState (R:=R) hU σ) c hc hcR A fixedX hr hrR hwX pX)
    (hfixed : ((PhysicalFixedCollarUniqueness.readout (H:=H) F (Region.basePoint F)).ancilla A).mapState
        (((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F (Region.basePoint F)
          (8*r) (eight_nonneg hr) hwide r hWV)).ancilla A).mapState ρphys) :
    ((copyReadout H (originalSource H pX) j hj L hT).ancilla A).mapState
      (((SourceOriginalSubsourceReadout.hostChannel (H:=H) pX).ancilla A).mapState ρX) =
      ((restriction (H:=H.siteBasis)
        (SourceOriginalSubsourceReadout.labels_subset_window fixed r hV hWV L hL)).ancilla A).mapState ρphys := by
  have heq := SelectedSubsourceRecoveryAgreement.original_subsource_eq_finite_reference
    F hU σ hV hVU hr hwide hrR hrec hW hWV pX fixedX hwX e he hvisible hwitness
    A ρphys hm ρX hρX hfixed
  exact SourceOriginalSubsourceReadout.copyReadout_eq_of_original_eq
    e hvisible fixed r hV hW hWV j hj L hL hT hmap A ρX ρphys heq

end ExtendibilityPaper.SourceReadoutRecoveryAgreement
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SourceReadoutRecoveryAgreement.copyReadout_eq_finite_reference
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
