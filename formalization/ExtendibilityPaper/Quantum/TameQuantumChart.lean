import ExtendibilityPaper.Quantum.TameAnchoredChannel

/-! A single simultaneous selection of the physical macro channels in an
actual source chart. The finite-domain parameter space carries the subspace
topology, so no openness of an exact data-buffer condition is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameQuantumChart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional TameAnchoredChannel
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}

structure Chart (data : BallDataOn H U R) (hr : 0<r) (hw : 8*r<R) (hrR : r≤R)
    (p : Point b R) where
  anchor : Anchor p hr hw
  macroChannel : (q : anchor.domain) → q.val.HasDataBuffer U (8*r) →
    QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw)
  preserves : ∀ q hb, MacroPreserves.{u,v,w,uA} data hrR q.val (macroChannel q hb)
  core : ∀ q hb, MacroCore.{u,v,w,uA} q.val (macroChannel q hb)

theorem exists_chart (p : Point b R) (data : BallDataOn H U R)
    {micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r) (hscale : r≤MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    Nonempty (Chart.{u,v,w,uA} data hr (MainScales.working_width_lt hr hscale)
      (MainScales.reference_le_data hr hscale) p) := by
  obtain ⟨a⟩ := exists_anchor p hr (MainScales.working_width_lt hr hscale)
  obtain ⟨Ψ,hΨ⟩ := exists_macros a data hmicro hsmall hscale hdata
  exact ⟨⟨a,Ψ,fun q hb => (hΨ q hb).1,fun q hb => (hΨ q hb).2.1⟩⟩

namespace Chart
variable {data : BallDataOn H U R} {p : Point b R}
variable (C : Chart.{u,v,w,uA} data hr hw hrR p)

def domain : Set (BufferedPoint b R (8*r) U) := Subtype.val ⁻¹' C.anchor.domain

theorem isOpen_domain : IsOpen C.domain :=
  C.anchor.isOpen_domain.preimage continuous_subtype_val

theorem mem_domain (hp : p.HasDataBuffer U (8*r)) :
    (⟨p,hp⟩ : BufferedPoint b R (8*r) U) ∈ C.domain := C.anchor.mem_domain

def channel {q s : BufferedPoint b R (8*r) U} (hq : q∈C.domain) (hs : s∈C.domain) :
    QChannel (OriginalBasis (H:=H) q.val) (OriginalBasis (H:=H) s.val) :=
  C.anchor.channel ⟨q.val,hq⟩ ⟨s.val,hs⟩ (C.macroChannel ⟨q.val,hq⟩ q.property)

theorem channel_preserves {q s : BufferedPoint b R (8*r) U}
    (hq : q∈C.domain) (hs : s∈C.domain) :
    MapsTo (C.channel hq hs).mapState (states data hr hw hrR q.val) (states data hr hw hrR s.val) ∧
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo ((C.channel hq hs).ancilla A).mapState
        (statesA data hr hw hrR q.val A) (statesA data hr hw hrR s.val A) :=
  C.anchor.channel_preserves data hrR ⟨q.val,hq⟩ ⟨s.val,hs⟩
    (C.macroChannel ⟨q.val,hq⟩ q.property) (C.preserves ⟨q.val,hq⟩ q.property)

end Chart
end ExtendibilityPaper.TameQuantumChart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameQuantumChart.exists_chart,
      ``ExtendibilityPaper.TameQuantumChart.Chart.isOpen_domain,
      ``ExtendibilityPaper.TameQuantumChart.Chart.channel_preserves] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
