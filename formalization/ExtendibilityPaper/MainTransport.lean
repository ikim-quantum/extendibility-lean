import ExtendibilityPaper.MainScaleConstants
import ExtendibilityPaper.Quantum.TameTransportAtlas
import ExtendibilityPaper.Transport.AtlasQuantum
import ExtendibilityPaper.Transport.Pullback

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

/-- A simultaneous physical assignment on the exact finite-domain parameter
space. The paths and homotopies remain inside the prescribed data buffer. -/
def bufferedTransport :
    QuantumHomotopyTransport (fun q : BufferedPoint b R (8*r) U =>
      states data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) := by
  let hm := MainScales.constants_transport_bound hr hscale
  let L := TameQuantumChart.atlas.{u,v,w,uA} (b:=b) data hr hmicro hsmall hm hdata
  let reps (c q s : BufferedPoint b R (8*r) U) (hq : q∈L.domain c) (hs : s∈L.domain c) :=
    (chosenChart.{u,v,w,uA} data hr hmicro hsmall hm hdata c).iso
    (MainScales.reconstruction_bound hr hm) hmicro (MainScales.microscopic_bound hsmall) hdata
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

include hmicro hsmall hdata in
theorem hasQuantumHomotopyTransport_buffered :
    HasQuantumHomotopyTransport (fun q : BufferedPoint b R (8*r) U =>
      states data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) :=
  physicalTransport_has (bufferedTransport.{u,v,w,0} data hr hmicro hsmall hscale hdata)

/-- The global-data specialization has no extra buffer restriction. Its
channels are literally those of the corresponding buffered image paths. -/
def transport (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r)) :
    QuantumHomotopyTransport (fun p : Point b R =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p) :=
  (bufferedTransport.{u,v,w,uA} D hr hmicro hsmall hscale hD).pullback
    (fun p : Point b R => (⟨p,p.hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (continuous_id.subtype_mk _)

include hmicro hsmall in
/-- Main tame isomorphism theorem: one CPTP-represented assignment for all
paths, satisfying identity, composition, reversal and endpoint-fixed homotopy.
There is no assumed local comparison, global state, or IC nonemptiness. -/
theorem hasQuantumHomotopyTransport (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r)) :
    HasQuantumHomotopyTransport (fun p : Point b R =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p) :=
  physicalTransport_has (transport.{u,v,w,0} hr hmicro hsmall hscale D hD)

end ExtendibilityPaper.TameTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameTransport.bufferedTransport,
      ``ExtendibilityPaper.TameTransport.hasQuantumHomotopyTransport_buffered,
      ``ExtendibilityPaper.TameTransport.transport,
      ``ExtendibilityPaper.TameTransport.hasQuantumHomotopyTransport] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
