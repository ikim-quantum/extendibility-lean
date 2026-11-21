import ExtendibilityPaper.Quantum.TameSelectedQuantumChartOverlap
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoherence
import ExtendibilityPaper.Transport.Atlas

/-! The actual geometric and quantum construction discharges every local
atlas obligation: open coverage, physical inverse channels, triangles, and
local compatibility on overlaps. No transport or readout law is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedQuantumChart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel TameSelectedAnchoredChannel Transport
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
variable {data : BallDataOn H U R} {f : Point b R} {K : Set N}
variable {p : BufferedRelativePoint f K (8*r) U}
variable {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
variable (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
variable (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

namespace Chart
variable (C : Chart.{u,v,w,uA} data f K hr hw hrR p)

def iso {q s : BufferedRelativePoint f K (8*r) U} (hq : q∈C.domain) (hs : s∈C.domain) :
    ChannelIso (states data K hr hw hrR q.val) (states data K hr hw hrR s.val) :=
  C.anchor.channelIso data hrR hscale hmicro hsmall hK hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ q.property.2 s.property.2
    (C.macroChannel ⟨q.val,hq⟩ q.property.2) (C.macroChannel ⟨s.val,hs⟩ s.property.2)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _)

/-- The atlas uses the already constructed physical comparison. -/
theorem iso_forward {q s : BufferedRelativePoint f K (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) :
    (C.iso hscale hmicro hsmall hK hdata hq hs).forward = C.channel hq hs := rfl

theorem iso_backward {q s : BufferedRelativePoint f K (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) :
    (C.iso hscale hmicro hsmall hK hdata hq hs).backward = C.channel hs hq := rfl

theorem iso_self (q : BufferedRelativePoint f K (8*r) U) (hq : q∈C.domain) :
    (C.iso hscale hmicro hsmall hK hdata hq hq).toEquiv = Equiv.refl (states data K hr hw hrR q.val) := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_diagonal_state data hrR hscale hmicro hsmall hK hdata
    ⟨q.val,hq⟩ q.property.2 (C.macroChannel ⟨q.val,hq⟩ q.property.2)
    (C.core _ _) (C.preserves _ _) ρ.val ρ.property

theorem iso_triangle (q s t : BufferedRelativePoint f K (8*r) U)
    (hq : q∈C.domain) (hs : s∈C.domain) (ht : t∈C.domain) :
    (C.iso hscale hmicro hsmall hK hdata hq hs).toEquiv.trans
      (C.iso hscale hmicro hsmall hK hdata hs ht).toEquiv =
        (C.iso hscale hmicro hsmall hK hdata hq ht).toEquiv := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_triangle_state data hrR hscale hmicro hsmall hK hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ ⟨t.val,ht⟩ t.property.2
    (C.macroChannel ⟨q.val,hq⟩ q.property.2) (C.macroChannel ⟨s.val,hs⟩ s.property.2)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _) ρ.val ρ.property

end Chart
end LocalLaws

variable (data : BallDataOn H U R) (f : Point b R) (K : Set N) (hr : 0<r)
variable {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
variable (hmain : r≤MainScales.macroscopic d*R)
variable (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- Every chart and every physical channel is chosen simultaneously before
any path. Later path subdivision uses only this fixed geometric cover. -/
def chosenChart (p : BufferedRelativePoint f K (8*r) U) :
    Chart.{u,v,w,uA} data f K hr (MainScales.working_width_lt hr hmain)
      (MainScales.reference_le_data hr hmain) p :=
  Classical.choice (exists_chart data f K p hr hmicro hsmall hmain hdata hK)

/-- A geometric atlas of actual constrained-state equivalences on the
exact buffered parameter space, including possibly empty fibers. -/
def atlas : AtlasTransport (BufferedRelativePoint f K (8*r) U)
    (fun q => states data K hr (MainScales.working_width_lt hr hmain)
      (MainScales.reference_le_data hr hmain) q.val) (BufferedRelativePoint f K (8*r) U) where
  domain c := (chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c).domain
  isOpen_domain c := (chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c).isOpen_domain
  covers q := ⟨q,(chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata q).mem_domain⟩
  identify c {_ _} hq hs := ((chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c).iso
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hK hdata hq hs).toEquiv
  identify_self c q hq := (chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c).iso_self
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hK hdata q hq
  identify_triangle c q s t hq hs ht := (chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c).iso_triangle
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hK hdata q s t hq hs ht
  overlap c c' x hc hc' := by
    let C := chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c
    let D := chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hmain hK hdata c'
    obtain ⟨V,hV,hx,hVD,hagree⟩ := C.exists_open_channel_overlap D
      (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hK hdata x ⟨hc,hc'⟩
    refine ⟨V,hV,hx,hVD,?_⟩
    intro q s hq hs
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact (hagree q s hq hs).1 ρ.property

end ExtendibilityPaper.TameSelectedQuantumChart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_forward,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_backward,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_self,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_triangle,
      ``ExtendibilityPaper.TameSelectedQuantumChart.chosenChart,
      ``ExtendibilityPaper.TameSelectedQuantumChart.atlas] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
