import ExtendibilityPaper.MainScaleConstants
import ExtendibilityPaper.Quantum.TameSelectedTransportAtlasAncilla
import ExtendibilityPaper.Transport.AtlasQuantum
import ExtendibilityPaper.Transport.AtlasAncilla

/-! Tame transport from raw microscopic extendibility. The local source
charts, positive witnesses, inverse laws, triangles and overlap germs are
constructed in the imported proofs. The channels below are their finite
physical composites along continuous paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel TameSelectedQuantumChart Transport
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (f : Point b R) (K : Set N) (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R)
variable (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- A simultaneous physical assignment on the exact finite-domain parameter
space. The paths and homotopies remain inside the prescribed data buffer. -/
def bufferedTransport :
    QuantumHomotopyTransport (fun q : BufferedRelativePoint f K (8*r) U =>
      states data K hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameSelectedQuantumChart.atlas.{u,v,w,uA} (b:=b) data f K hr hmicro hsmall hm hK hdata
  let reps (c q s : BufferedRelativePoint f K (8*r) U) (hq : q∈L.domain c) (hs : s∈L.domain c) :=
    (chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hm hK hdata c).iso
    (MainScales.reconstruction_bound hr hm) hmicro (MainScales.microscopic_bound hsmall) hK hdata
    (q:=q) (s:=s) hq hs
  exact L.quantumHomotopyTransport reps (fun _ _ _ _ _ => rfl)

private theorem physicalTransport_has {X : Type*} [TopologicalSpace X]
    {B : X→Type*} [∀x,Fintype (B x)] [∀x,DecidableEq (B x)]
    {S : ∀x,StateSet (B x)} (T : QuantumHomotopyTransport S) :
    HasQuantumHomotopyTransport S := by
  let F : HomotopyTransport X (fun x => S x) := {
    action := fun p => (T.comparison p).toEquiv
    action_refl := T.comparison_refl
    action_trans := T.comparison_trans
    action_symm := T.comparison_symm
    action_homotopic := T.comparison_homotopic }
  exact ⟨F,fun _ _ p => ⟨T.comparison p,rfl⟩⟩

include hmicro hsmall hK hdata in
theorem hasQuantumHomotopyTransport_buffered :
    HasQuantumHomotopyTransport (fun q : BufferedRelativePoint f K (8*r) U =>
      states data K hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) :=
  physicalTransport_has (bufferedTransport.{u,v,w,0} data f K hr hmicro hsmall hscale hK hdata)

/-- The same chosen geometric charts and macro channels give joint transport
for every spectator; no choice is repeated after selecting that spectator. -/
def bufferedTransportWithAncilla (A : Type uA) [Fintype A] [DecidableEq A] :
    QuantumHomotopyTransport (fun q : BufferedRelativePoint f K (8*r) U =>
      statesA data K hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val A) :=
  let hm := MainScales.constants_transport_bound hr hscale
  (atlasWithAncilla data f K hr hmicro hsmall hm hK hdata A).quantumHomotopyTransport
    (atlasRepresentativeWithAncilla data f K hr hmicro hsmall hm hK hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data f K hr hmicro hsmall hm hK hdata A)

/-- The retained physical comparison induces exactly the ordinary atlas action. -/
theorem bufferedTransport_toEquiv {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s) :
    ((bufferedTransport.{u,v,w,uA} data f K hr hmicro hsmall hscale hK hdata).comparison γ).toEquiv =
      (TameSelectedQuantumChart.atlas.{u,v,w,uA} data f K hr hmicro hsmall
        (MainScales.constants_transport_bound hr hscale) hK hdata).pathAction γ := by
  let hm := MainScales.constants_transport_bound hr hscale
  exact (TameSelectedQuantumChart.atlas.{u,v,w,uA} data f K hr hmicro hsmall hm hK hdata).pathComparison_toEquiv
    (atlasRepresentative data f K hr hmicro hsmall hm hK hdata)
    (atlasRepresentative_toEquiv data f K hr hmicro hsmall hm hK hdata) γ

/-- The joint comparison induces exactly the atlas action built from the
same fixed physical charts and macro channels. -/
theorem bufferedTransportWithAncilla_toEquiv (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data f K hr hmicro hsmall hscale hK hdata A).comparison γ).toEquiv =
      (atlasWithAncilla data f K hr hmicro hsmall
        (MainScales.constants_transport_bound hr hscale) hK hdata A).pathAction γ := by
  let hm := MainScales.constants_transport_bound hr hscale
  exact (atlasWithAncilla data f K hr hmicro hsmall hm hK hdata A).pathComparison_toEquiv
    (atlasRepresentativeWithAncilla data f K hr hmicro hsmall hm hK hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data f K hr hmicro hsmall hm hK hdata A) γ

/-- Exact equality of physical CPTP maps, not merely their admitted-state actions. -/
theorem bufferedTransportWithAncilla_forward (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data f K hr hmicro hsmall hscale hK hdata A).comparison γ).forward =
      ((bufferedTransport.{u,v,w,uA} data f K hr hmicro hsmall hscale hK hdata).comparison γ).forward.ancilla A := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameSelectedQuantumChart.atlas.{u,v,w,uA} (b:=b) data f K hr hmicro hsmall hm hK hdata
  let LA := atlasWithAncilla (b:=b) data f K hr hmicro hsmall hm hK hdata A
  exact L.pathComparison_forward_ancilla A LA rfl
    (atlasRepresentative data f K hr hmicro hsmall hm hK hdata)
    (atlasRepresentativeWithAncilla data f K hr hmicro hsmall hm hK hdata A)
    (fun _ _ _ _ _ _ _ => rfl) γ

theorem bufferedTransportWithAncilla_backward (A : Type uA) [Fintype A] [DecidableEq A]
    {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s) :
    ((bufferedTransportWithAncilla data f K hr hmicro hsmall hscale hK hdata A).comparison γ).backward =
      ((bufferedTransport.{u,v,w,uA} data f K hr hmicro hsmall hscale hK hdata).comparison γ).backward.ancilla A := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameSelectedQuantumChart.atlas.{u,v,w,uA} (b:=b) data f K hr hmicro hsmall hm hK hdata
  let LA := atlasWithAncilla (b:=b) data f K hr hmicro hsmall hm hK hdata A
  exact L.pathComparison_backward_ancilla A LA rfl
    (atlasRepresentative data f K hr hmicro hsmall hm hK hdata)
    (atlasRepresentativeWithAncilla data f K hr hmicro hsmall hm hK hdata A)
    (fun _ _ _ _ _ _ _ => rfl) γ


end ExtendibilityPaper.TameSelectedTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedTransport.bufferedTransport,
      ``ExtendibilityPaper.TameSelectedTransport.hasQuantumHomotopyTransport_buffered,
      ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla,
      ``ExtendibilityPaper.TameSelectedTransport.bufferedTransport_toEquiv,
      ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_toEquiv,
      ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_forward,
      ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_backward] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
