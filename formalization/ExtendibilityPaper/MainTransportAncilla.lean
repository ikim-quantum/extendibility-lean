import ExtendibilityPaper.MainTransport
import ExtendibilityPaper.Quantum.TameTransportAtlasAncilla
import ExtendibilityPaper.Transport.AtlasAncilla

/-! Tame transport from raw microscopic extendibility. The local source
charts, positive witnesses, inverse laws, triangles and overlap germs are
constructed in the imported proofs. The channels below are their finite
physical composites along continuous paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional TameQuantumChart Transport
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))


/-- The same chosen geometric charts and macro channels give joint transport
for every spectator; no choice is repeated after selecting that spectator. -/
def bufferedTransportWithAncilla (A : Type uA) [Fintype A] [DecidableEq A] :
    QuantumHomotopyTransport (fun q : BufferedPoint b R (8*r) U =>
      statesA data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val A) :=
  let hm := MainScales.constants_transport_bound hr hscale
  (atlasWithAncilla data hr hmicro hsmall hm hdata A).quantumHomotopyTransport
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hm hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data hr hmicro hsmall hm hdata A)

/-- The retained physical comparison induces exactly the ordinary atlas action. -/
theorem bufferedTransport_toEquiv {q s : BufferedPoint b R (8*r) U} (γ : Path q s) :
    ((bufferedTransport.{u,v,w,uA} data hr hmicro hsmall hscale hdata).comparison γ).toEquiv =
      (TameQuantumChart.atlas.{u,v,w,uA} data hr hmicro hsmall
        (MainScales.constants_transport_bound hr hscale) hdata).pathAction γ := by
  let hm := MainScales.constants_transport_bound hr hscale
  exact (TameQuantumChart.atlas.{u,v,w,uA} data hr hmicro hsmall hm hdata).pathComparison_toEquiv
    (atlasRepresentative data hr hmicro hsmall hm hdata)
    (atlasRepresentative_toEquiv data hr hmicro hsmall hm hdata) γ

/-- The joint comparison induces exactly the atlas action built from the
same fixed physical charts and macro channels. -/
theorem bufferedTransportWithAncilla_toEquiv (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedPoint b R (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data hr hmicro hsmall hscale hdata A).comparison γ).toEquiv =
      (atlasWithAncilla data hr hmicro hsmall
        (MainScales.constants_transport_bound hr hscale) hdata A).pathAction γ := by
  let hm := MainScales.constants_transport_bound hr hscale
  exact (atlasWithAncilla data hr hmicro hsmall hm hdata A).pathComparison_toEquiv
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hm hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data hr hmicro hsmall hm hdata A) γ

/-- Exact equality of physical CPTP maps, not merely their admitted-state actions. -/
theorem bufferedTransportWithAncilla_forward (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedPoint b R (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data hr hmicro hsmall hscale hdata A).comparison γ).forward =
      ((bufferedTransport.{u,v,w,uA} data hr hmicro hsmall hscale hdata).comparison γ).forward.ancilla A := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameQuantumChart.atlas.{u,v,w,uA} (b:=b) data hr hmicro hsmall hm hdata
  let LA := atlasWithAncilla (b:=b) data hr hmicro hsmall hm hdata A
  exact L.pathComparison_forward_ancilla A LA rfl
    (atlasRepresentative data hr hmicro hsmall hm hdata)
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hm hdata A)
    (fun _ _ _ _ _ _ _ => rfl) γ

theorem bufferedTransportWithAncilla_backward (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedPoint b R (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data hr hmicro hsmall hscale hdata A).comparison γ).backward =
      ((bufferedTransport.{u,v,w,uA} data hr hmicro hsmall hscale hdata).comparison γ).backward.ancilla A := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameQuantumChart.atlas.{u,v,w,uA} (b:=b) data hr hmicro hsmall hm hdata
  let LA := atlasWithAncilla (b:=b) data hr hmicro hsmall hm hdata A
  exact L.pathComparison_backward_ancilla A LA rfl
    (atlasRepresentative data hr hmicro hsmall hm hdata)
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hm hdata A)
    (fun _ _ _ _ _ _ _ => rfl) γ

/-- Global-data joint transport is the literal pullback of the buffered construction. -/
def transportWithAncilla (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A] :
    QuantumHomotopyTransport (fun p : Point b R =>
      statesA D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p A) :=
  (bufferedTransportWithAncilla D hr hmicro hsmall hscale hD A).pullback
    (fun p : Point b R => (⟨p,p.hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (continuous_id.subtype_mk _)

theorem transportWithAncilla_forward (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A] {q s : Point b R} (γ : Path q s) :
    ((transportWithAncilla hr hmicro hsmall hscale D hD A).comparison γ).forward =
      ((transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison γ).forward.ancilla A :=
  bufferedTransportWithAncilla_forward D hr hmicro hsmall hscale hD A _

theorem transportWithAncilla_backward (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A] {q s : Point b R} (γ : Path q s) :
    ((transportWithAncilla hr hmicro hsmall hscale D hD A).comparison γ).backward =
      ((transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison γ).backward.ancilla A :=
  bufferedTransportWithAncilla_backward D hr hmicro hsmall hscale hD A _

end ExtendibilityPaper.TameTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameTransport.bufferedTransportWithAncilla,
      ``ExtendibilityPaper.TameTransport.bufferedTransport_toEquiv,
      ``ExtendibilityPaper.TameTransport.bufferedTransportWithAncilla_toEquiv,
      ``ExtendibilityPaper.TameTransport.bufferedTransportWithAncilla_forward,
      ``ExtendibilityPaper.TameTransport.bufferedTransportWithAncilla_backward,
      ``ExtendibilityPaper.TameTransport.transportWithAncilla,
      ``ExtendibilityPaper.TameTransport.transportWithAncilla_forward,
      ``ExtendibilityPaper.TameTransport.transportWithAncilla_backward] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
