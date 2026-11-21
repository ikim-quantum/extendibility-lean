import ExtendibilityPaper.Quantum.CommonPhysicalFixedCollar
import ExtendibilityPaper.Quantum.PhysicalFixedCollarUniqueness
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource

/-! # Common physical collars in original host coordinates

An actual common source-collar image transfers its whole joint physical
reference from the original X state to the original Y readout. This is a
partial-trace and coordinate identity; no local consistency, recovery,
microscopic axiom or extension of the joint physical state is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.CommonOriginalFixedCollar
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints
universe u vX wX vY wY uA
variable {d:ℕ} [NeZero d]
variable {H:AmbientSpinSystem.{0,u} (Ambient d)}
variable {MX:Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX:Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {MY:Type vY} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY:Type wY} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [IsManifold (𝓡∂ d) ∞ MY] [IsManifold (𝓡 (d-1)) ∞ NY]
variable [CompactSpace MY] [T2Space MY]
variable {bX:SmoothBoundary d MX NX} {bY:SmoothBoundary d MY NY}
variable {R r:ℝ} {fixedX:Set NX} {fixedY:Set NY}
variable (FX:Reference bX R fixedX) (pX:Region FX) (FY:Reference bY R fixedY)
variable (hr:0<r) (hwide:8*r<R)
private theorem eight_nonneg {t:ℝ} (h:0<t) : 0≤8*t := by linarith
variable (e:SourceEmbedding (workingSource H FY.base (8*r) (eight_nonneg hr) hwide)
  (workingSource H pX.val (8*r) (eight_nonneg hr) hwide))
variable (hvisible:e.map '' visibleRegion bY (8*r)⊆visibleRegion bX (8*r))
variable (hcollar:PhysicalFixedCollarSubsource.hostCollar FY (Region.basePoint FY) e=
  original bX (8*r) '' (Region.collar FX pX).region)

private def identity := CommonPhysicalFixedCollar.identityEmbedding
  (workingSource H pX.val (8*r) (eight_nonneg hr) hwide)

private theorem identity_visible :
    (identity FX pX hr hwide (H:=H)).map '' visibleRegion bX (8*r)⊆visibleRegion bX (8*r) := by
  rintro z ⟨x,hx,rfl⟩
  exact hx

private theorem identity_collar :
    PhysicalFixedCollarSubsource.hostCollar FX pX (identity FX pX hr hwide (H:=H))=
      original bX (8*r) '' (Region.collar FX pX).region := by
  simp [PhysicalFixedCollarSubsource.hostCollar,identity,CommonPhysicalFixedCollar.identityEmbedding]

variable {V:Set (Ambient d)} (hV:Bornology.IsBounded V)
variable (hBX:PhysicalFixedCollar.physicalRegion FX⊆V)

include hcollar hBX in
/-- The same actual host collar lies in the same smaller physical window. -/
theorem physicalRegion_subset : PhysicalFixedCollar.physicalRegion FY⊆V :=
  CommonPhysicalFixedCollar.physicalRegion_subset FX pX (identity FX pX hr hwide)
    FY (Region.basePoint FY) e (identity_collar FX pX hr hwide) hcollar hBX

include hcollar in
/-- Transfer the complete joint collar density without changing the host
state, the physical reference, or either original source's coordinates. -/
theorem transfer_readout
    (A:Type uA) [Fintype A] [DecidableEq A]
    (ρX:QState (A×OriginalBasis (H:=H) pX.val))
    (ρphys:QState (A×H.RegionBasis V hV))
    (hX:((PhysicalFixedCollarUniqueness.readout (H:=H) FX pX).ancilla A).mapState ρX=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys) :
    ((PhysicalFixedCollarUniqueness.readout (H:=H) FY (Region.basePoint FY)).ancilla A).mapState
        (((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX)=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FY) hV
        (physicalRegion_subset FX pX FY hr hwide e hcollar hBX)).ancilla A).mapState ρphys := by
  have hinput : ((PhysicalFixedCollar.toPhysical H FX).ancilla A).mapState
      (((TameRelativeStateFamily.readout H FX pX).ancilla A).mapState
        (((SelectedSubsourceReadout.channel (identity FX pX hr hwide)
          (identity_visible FX pX hr hwide)).ancilla A).mapState
          (((fromOriginal (8*r) (eight_nonneg hr) hwide pX.val).ancilla A).mapState ρX)))=
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys := by
    rw [show ((SelectedSubsourceReadout.channel (identity FX pX hr hwide)
        (identity_visible FX pX hr hwide)).ancilla A).mapState
        (((fromOriginal (8*r) (eight_nonneg hr) hwide pX.val).ancilla A).mapState ρX)=ρX from
      CommonPhysicalFixedCollar.identity_channel_fromOriginal_ancilla_state pX.val A ρX]
    exact hX
  have hh:=CommonPhysicalFixedCollar.transfer_readout FX pX (identity FX pX hr hwide)
    FY (Region.basePoint FY) e (identity_collar FX pX hr hwide) hcollar hV hBX
    (identity_visible FX pX hr hwide) hvisible A
    (((fromOriginal (8*r) (eight_nonneg hr) hwide pX.val).ancilla A).mapState ρX) ρphys hinput
  simpa only [PhysicalFixedCollarUniqueness.readout,QChannel.mapState_ancilla_comp,
    SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] using hh

end ExtendibilityPaper.CommonOriginalFixedCollar
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.CommonOriginalFixedCollar.physicalRegion_subset,
      ``ExtendibilityPaper.CommonOriginalFixedCollar.transfer_readout] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
