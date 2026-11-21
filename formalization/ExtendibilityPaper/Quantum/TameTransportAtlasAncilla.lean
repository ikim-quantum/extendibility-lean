import ExtendibilityPaper.Quantum.TameTransportAtlas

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

/-- The same anchor and macro choices, extended by an arbitrary spectator. -/
def isoWithAncilla {q s : BufferedPoint b R (8*r) U} (hq : q∈C.domain) (hs : s∈C.domain)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    ChannelIso (statesA data hr hw hrR q.val A) (statesA data hr hw hrR s.val A) :=
  C.anchor.channelIsoWithAncilla data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ q.property s.property
    (C.macroChannel ⟨q.val,hq⟩ q.property) (C.macroChannel ⟨s.val,hs⟩ s.property)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _) A

theorem isoWithAncilla_forward {q s : BufferedPoint b R (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) (A : Type uA) [Fintype A] [DecidableEq A] :
    (C.isoWithAncilla hscale hmicro hsmall hdata hq hs A).forward =
      (C.iso hscale hmicro hsmall hdata hq hs).forward.ancilla A := rfl

theorem isoWithAncilla_backward {q s : BufferedPoint b R (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) (A : Type uA) [Fintype A] [DecidableEq A] :
    (C.isoWithAncilla hscale hmicro hsmall hdata hq hs A).backward =
      (C.iso hscale hmicro hsmall hdata hq hs).backward.ancilla A := rfl

theorem isoWithAncilla_self (q : BufferedPoint b R (8*r) U) (hq : q∈C.domain)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    (C.isoWithAncilla hscale hmicro hsmall hdata hq hq A).toEquiv =
      Equiv.refl (statesA data hr hw hrR q.val A) := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_diagonal data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ q.property (C.macroChannel ⟨q.val,hq⟩ q.property)
    (C.core _ _) (C.preserves _ _) A ρ.val ρ.property

theorem isoWithAncilla_triangle (q s t : BufferedPoint b R (8*r) U)
    (hq : q∈C.domain) (hs : s∈C.domain) (ht : t∈C.domain)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    (C.isoWithAncilla hscale hmicro hsmall hdata hq hs A).toEquiv.trans
      (C.isoWithAncilla hscale hmicro hsmall hdata hs ht A).toEquiv =
        (C.isoWithAncilla hscale hmicro hsmall hdata hq ht A).toEquiv := by
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact C.anchor.channel_triangle data hrR hscale hmicro hsmall hdata
    ⟨q.val,hq⟩ ⟨s.val,hs⟩ ⟨t.val,ht⟩ t.property
    (C.macroChannel ⟨q.val,hq⟩ q.property) (C.macroChannel ⟨s.val,hs⟩ s.property)
    (C.core _ _) (C.core _ _) (C.preserves _ _) (C.preserves _ _) A ρ.val ρ.property

end Chart
end LocalLaws

variable (data : BallDataOn H U R) (hr : 0<r)
variable {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
variable (hmain : r≤MainScales.macroscopic d*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- Joint atlas on exactly the original geometric cover: no new anchor or
macro channel is selected after choosing the spectator. -/
def atlasWithAncilla (A : Type uA) [Fintype A] [DecidableEq A] :
    AtlasTransport (BufferedPoint b R (8*r) U)
      (fun q => statesA data hr (MainScales.working_width_lt hr hmain)
        (MainScales.reference_le_data hr hmain) q.val A) (BufferedPoint b R (8*r) U) where
  domain c := (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).domain
  isOpen_domain c := (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).isOpen_domain
  covers q := ⟨q,(chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata q).mem_domain q.property⟩
  identify c {_ _} hq hs := ((chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).isoWithAncilla
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata hq hs A).toEquiv
  identify_self c q hq := (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).isoWithAncilla_self
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata q hq A
  identify_triangle c q s t hq hs ht := (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).isoWithAncilla_triangle
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata q s t hq hs ht A
  overlap c c' x hc hc' := by
    let C := chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c
    let D := chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c'
    obtain ⟨V,hV,hx,hVD,hagree⟩ := C.exists_open_channel_overlap D
      (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata x ⟨hc,hc'⟩
    refine ⟨V,hV,hx,hVD,?_⟩
    intro q s hq hs
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact (hagree q s hq hs).2 A ρ.property

theorem atlasWithAncilla_domain (A : Type uA) [Fintype A] [DecidableEq A] :
    (atlasWithAncilla (H:=H) (b:=b) data hr hmicro hsmall hmain hdata A).domain =
      (atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain := rfl

/-- Ordinary representatives from the fixed chosen charts. -/
def atlasRepresentative (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :=
  (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).iso
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata hq hs

/-- Joint representatives use the same charts and macro choices. -/
def atlasRepresentativeWithAncilla (A : Type uA) [Fintype A] [DecidableEq A]
    (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :=
  (chosenChart.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata c).isoWithAncilla
    (MainScales.reconstruction_bound hr hmain) hmicro (MainScales.microscopic_bound hsmall) hdata hq hs A

theorem atlasRepresentative_toEquiv (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :
    (atlasRepresentative data hr hmicro hsmall hmain hdata c q s hq hs).toEquiv =
      (atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).identify c (x:=q) (y:=s) hq hs := rfl

theorem atlasRepresentativeWithAncilla_toEquiv (A : Type uA) [Fintype A] [DecidableEq A]
    (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hmain hdata A c q s hq hs).toEquiv =
      (atlasWithAncilla (H:=H) (b:=b) data hr hmicro hsmall hmain hdata A).identify c (x:=q) (y:=s) hq hs := rfl

theorem atlasRepresentativeWithAncilla_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hmain hdata A c q s hq hs).forward =
      (atlasRepresentative data hr hmicro hsmall hmain hdata c q s hq hs).forward.ancilla A := rfl

theorem atlasRepresentativeWithAncilla_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (c q s : BufferedPoint b R (8*r) U)
    (hq : q∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c)
    (hs : s∈(atlas.{u,v,w,uA} (H:=H) (b:=b) data hr hmicro hsmall hmain hdata).domain c) :
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hmain hdata A c q s hq hs).backward =
      (atlasRepresentative data hr hmicro hsmall hmain hdata c q s hq hs).backward.ancilla A := rfl

end ExtendibilityPaper.TameQuantumChart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameQuantumChart.Chart.isoWithAncilla,
      ``ExtendibilityPaper.TameQuantumChart.atlasWithAncilla,
      ``ExtendibilityPaper.TameQuantumChart.atlasRepresentativeWithAncilla_forward,
      ``ExtendibilityPaper.TameQuantumChart.atlasRepresentativeWithAncilla_backward] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
