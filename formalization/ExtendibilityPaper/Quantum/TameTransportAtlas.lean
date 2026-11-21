import ExtendibilityPaper.Quantum.TameQuantumChartOverlap
import ExtendibilityPaper.Quantum.TameAnchoredCoherence
import ExtendibilityPaper.Transport.Atlas

/-! The actual geometric and quantum construction discharges every local
atlas obligation: open coverage, physical inverse channels, triangles, and
local compatibility on overlaps. No transport or readout law is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameQuantumChart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional TameAnchoredChannel Transport
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
section LocalLaws
variable {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}
variable {data : BallDataOn H U R} {p : Point b R}
variable {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
variable (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

namespace Chart
variable (C : Chart.{u,v,w,uA} data hr hw hrR p)

def iso {q s : BufferedPoint b R (8*r) U} (hq : q∈C.domain) (hs : s∈C.domain) :
    ChannelIso (states data hr hw hrR q.val) (states data hr hw hrR s.val) :=
  C.anchor.channelIso data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ q.property s.property
    (C.macroChannel ⟨q.val,hq⟩ q.property) (C.macroChannel ⟨s.val,hs⟩ s.property)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _)

theorem iso_self (q : BufferedPoint b R (8*r) U) (hq : q∈C.domain) :
    (C.iso hscale hmicro hsmall hdata hq hq).toEquiv = Equiv.refl (states data hr hw hrR q.val) := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_diagonal_state data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ q.property (C.macroChannel ⟨q.val,hq⟩ q.property)
    (C.core _ _) (C.preserves _ _) ρ.val ρ.property

theorem iso_triangle (q s t : BufferedPoint b R (8*r) U)
    (hq : q∈C.domain) (hs : s∈C.domain) (ht : t∈C.domain) :
    (C.iso hscale hmicro hsmall hdata hq hs).toEquiv.trans
      (C.iso hscale hmicro hsmall hdata hs ht).toEquiv =
        (C.iso hscale hmicro hsmall hdata hq ht).toEquiv := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_triangle_state data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ ⟨t.val,ht⟩ t.property
    (C.macroChannel ⟨q.val,hq⟩ q.property) (C.macroChannel ⟨s.val,hs⟩ s.property)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _) ρ.val ρ.property

end Chart
end LocalLaws

variable (data : BallDataOn H U R) (hr : 0<r)
variable {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
variable (hmain : r≤MainScales.macroscopic d*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- Every chart and every physical channel is chosen simultaneously before
any path. Later path subdivision uses only this fixed geometric cover. -/
def chosenChart (p : BufferedPoint b R (8*r) U) :
    Chart.{u,v,w,uA} data hr (MainScales.working_width_lt hr hmain)
      (MainScales.reference_le_data hr hmain) p.val :=
  Classical.choice (exists_chart p.val data hr hmicro hsmall hmain hdata)

/-- A geometric atlas of actual constrained-state equivalences on the
exact buffered parameter space, including possibly empty fibers. -/
def atlas : AtlasTransport (BufferedPoint b R (8*r) U)
    (fun q => states data hr (MainScales.working_width_lt hr hmain)
      (MainScales.reference_le_data hr hmain) q.val) (BufferedPoint b R (8*r) U) where
  domain c := (chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c).domain
  isOpen_domain c := (chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c).isOpen_domain
  covers q := ⟨q,(chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata q).mem_domain q.property⟩
  identify c {_ _} hq hs := ((chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c).iso
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata hq hs).toEquiv
  identify_self c q hq := (chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c).iso_self
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata q hq
  identify_triangle c q s t hq hs ht := (chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c).iso_triangle
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata q s t hq hs ht
  overlap c c' x hc hc' := by
    let C := chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c
    let D := chosenChart.{u,v,w,uA} data hr hmicro hsmall hmain hdata c'
    obtain ⟨V,hV,hx,hVD,hagree⟩ := C.exists_open_channel_overlap D
      (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata x ⟨hc,hc'⟩
    refine ⟨V,hV,hx,hVD,?_⟩
    intro q s hq hs
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact (hagree q s hq hs).1 ρ.property

end ExtendibilityPaper.TameQuantumChart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameQuantumChart.Chart.iso,
      ``ExtendibilityPaper.TameQuantumChart.Chart.iso_self,
      ``ExtendibilityPaper.TameQuantumChart.Chart.iso_triangle,
      ``ExtendibilityPaper.TameQuantumChart.atlas] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
