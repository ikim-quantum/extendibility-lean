import ExtendibilityPaper.Quantum.TameSelectedAnchorExistence

/-! A single simultaneous selection of the physical macro channels in an
actual source chart. The finite-domain parameter space carries the subspace
topology, so no openness of an exact data-buffer condition is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedQuantumChart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel TameSelectedAnchoredChannel
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}

/-- The exact finite-buffer subspace with fixed boundary positions and normals. -/
abbrev BufferedRelativePoint (f : Point b R) (K : Set N) (width : ℝ) (U : Set (Ambient d)) :=
  {q : Point b R // q ∈ stationaryRegion f K ∧ q.HasDataBuffer U width}

structure Chart (data : BallDataOn H U R) (f : Point b R) (K : Set N) (hr : 0<r) (hw : 8*r<R) (hrR : r≤R)
    (p : BufferedRelativePoint f K (8*r) U) where
  anchor : Anchor p.val K hr hw
  macroChannel : (q : anchor.domain) → q.val.HasDataBuffer U (8*r) →
    QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw)
  preserves : ∀ q hb, MacroPreserves.{u,v,w,uA} data K hrR q.val (macroChannel q hb)
  core : ∀ q hb, MacroCore.{u,v,w,uA} q.val K (macroChannel q hb)

theorem exists_chart (data : BallDataOn H U R) (f : Point b R) (K : Set N)
    (p : BufferedRelativePoint f K (8*r) U)
    {micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r) (hscale : r≤MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hK : IsClopen K) :
    Nonempty (Chart.{u,v,w,uA} data f K hr (MainScales.working_width_lt hr hscale)
      (MainScales.reference_le_data hr hscale) p) := by
  obtain ⟨a⟩ := exists_anchor p.val K hr (MainScales.working_width_lt hr hscale)
  obtain ⟨Ψ,hΨ⟩ := exists_macros a data hmicro hsmall hscale hdata hK
  exact ⟨⟨a,Ψ,fun q hb => (hΨ q hb).1,fun q hb => (hΨ q hb).2.1⟩⟩

namespace Chart
variable {data : BallDataOn H U R} {f : Point b R} {K : Set N}
variable {p : BufferedRelativePoint f K (8*r) U}
variable (C : Chart.{u,v,w,uA} data f K hr hw hrR p)

def domain : Set (BufferedRelativePoint f K (8*r) U) := Subtype.val ⁻¹' C.anchor.domain

theorem isOpen_domain : IsOpen C.domain :=
  (C.anchor.isOpen_preimage_stationaryRegion f p.property.1).preimage
    (show Continuous (fun q : BufferedRelativePoint f K (8*r) U =>
      (⟨q.val,q.property.1⟩ : stationaryRegion f K)) from continuous_subtype_val.subtype_mk _)

theorem mem_domain : p ∈ C.domain := C.anchor.mem_domain

def channel {q s : BufferedRelativePoint f K (8*r) U} (hq : q∈C.domain) (hs : s∈C.domain) :
    QChannel (OriginalBasis (H:=H) q.val) (OriginalBasis (H:=H) s.val) :=
  C.anchor.channel ⟨q.val,hq⟩ ⟨s.val,hs⟩ (C.macroChannel ⟨q.val,hq⟩ q.property.2)

theorem channel_preserves {q s : BufferedRelativePoint f K (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) :
    MapsTo (C.channel hq hs).mapState (states data K hr hw hrR q.val) (states data K hr hw hrR s.val) ∧
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo ((C.channel hq hs).ancilla A).mapState
        (statesA data K hr hw hrR q.val A) (statesA data K hr hw hrR s.val A) :=
  C.anchor.channel_preserves data hrR ⟨q.val,hq⟩ ⟨s.val,hs⟩
    (C.macroChannel ⟨q.val,hq⟩ q.property.2) (C.preserves ⟨q.val,hq⟩ q.property.2)

end Chart
end ExtendibilityPaper.TameSelectedQuantumChart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedQuantumChart.exists_chart,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isOpen_domain,
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.channel_preserves] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
