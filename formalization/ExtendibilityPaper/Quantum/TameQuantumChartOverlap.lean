import ExtendibilityPaper.Quantum.TameQuantumChart
import ExtendibilityPaper.Quantum.TameAnchoredChoice
import ExtendibilityPaper.Quantum.TameTrivialAncilla

/-! Actual quantum chart compatibility in the buffered parameter space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameQuantumChart.Chart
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
variable {data : BallDataOn H U R} {p p' : Point b R}

theorem exists_open_channel_overlap
    (C : Chart.{u,v,w,uA} data hr hw hrR p) (D : Chart.{u,v,w,uA} data hr hw hrR p')
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (x : BufferedPoint b R (8*r) U) (hx : x∈C.domain∩D.domain) :
    ∃ V : Set (BufferedPoint b R (8*r) U), IsOpen V ∧ x∈V ∧
      ∃ hV : V⊆C.domain∩D.domain,
        ∀ q s (hq : q∈V) (hs : s∈V),
          EqOn (C.channel (hV hq).1 (hV hs).1).mapState
            (D.channel (hV hq).2 (hV hs).2).mapState (states data hr hw hrR q.val) ∧
          ∀ (A : Type uA) [Fintype A] [DecidableEq A],
            EqOn ((C.channel (hV hq).1 (hV hs).1).ancilla A).mapState
              ((D.channel (hV hq).2 (hV hs).2).ancilla A).mapState
              (statesA data hr hw hrR q.val A) := by
  obtain ⟨W,hW,hxW,hWC,hWD,hagree⟩ := C.anchor.exists_open_channel_overlap D.anchor
    data hrR hscale hmicro hsmall hdata x.val hx
  let V : Set (BufferedPoint b R (8*r) U) := Subtype.val ⁻¹' W
  have hV : V⊆C.domain∩D.domain := fun _ hy => ⟨hWC hy,hWD hy⟩
  refine ⟨V,hW.preimage continuous_subtype_val,hxW,hV,?_⟩
  intro q s hq hs
  have hA (A : Type uA) [Fintype A] [DecidableEq A] :
      EqOn ((C.channel (hV hq).1 (hV hs).1).ancilla A).mapState
        ((D.channel (hV hq).2 (hV hs).2).ancilla A).mapState
        (statesA data hr hw hrR q.val A) :=
    hagree ⟨q.val,hq⟩ ⟨s.val,hs⟩ s.property
      (C.macroChannel ⟨q.val,hWC hq⟩ q.property) (D.macroChannel ⟨q.val,hWD hq⟩ q.property)
      (C.core ⟨q.val,hWC hq⟩ q.property) (D.core ⟨q.val,hWD hq⟩ q.property)
      (C.preserves ⟨q.val,hWC hq⟩ q.property).2 (D.preserves ⟨q.val,hWD hq⟩ q.property).2 A
  refine ⟨?_,hA⟩
  intro ρ hρ
  have he := hA PUnit.{uA+1}
    ((mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw hr hrR
      (by linarith) q.val ρ).mp hρ)
  rw [QChannel.ancilla_addTrivialAncilla_state,QChannel.ancilla_addTrivialAncilla_state] at he
  exact QChannel.addTrivialAncilla_mapState_injective he

end ExtendibilityPaper.TameQuantumChart.Chart

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.TameQuantumChart.Chart.exists_open_channel_overlap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Quantum chart overlap depends on unexpected axiom {ax}"
