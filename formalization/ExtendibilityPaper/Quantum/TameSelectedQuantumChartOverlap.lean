import ExtendibilityPaper.Quantum.TameSelectedQuantumChart
import ExtendibilityPaper.Quantum.TameSelectedAnchoredChoice
import ExtendibilityPaper.Quantum.TameSelectedTrivialAncilla
import ExtendibilityPaper.Quantum.TameSelectedAnchoredOverlapGeometry

/-! Actual quantum chart compatibility in the buffered parameter space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedQuantumChart.Chart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel TameSelectedAnchoredChannel
open TameSelectedStateFamily (mem_stateSet_iff_trivialAncilla)
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {hr : 0<r} {hw : 8*r<R} {hrR : r≤R}
variable {data : BallDataOn H U R} {f : Point b R} {K : Set N}
variable {p p' : BufferedRelativePoint f K (8*r) U}

theorem exists_open_channel_overlap
    (C : Chart.{u,v,w,uA} data f K hr hw hrR p) (D : Chart.{u,v,w,uA} data f K hr hw hrR p')
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (x : BufferedRelativePoint f K (8*r) U) (hx : x∈C.domain∩D.domain) :
    ∃ V : Set (BufferedRelativePoint f K (8*r) U), IsOpen V ∧ x∈V ∧
      ∃ hVV : V⊆C.domain∩D.domain,
        ∀ q s (hq : q∈V) (hs : s∈V),
          EqOn (C.channel (hVV hq).1 (hVV hs).1).mapState
            (D.channel (hVV hq).2 (hVV hs).2).mapState (states data K hr hw hrR q.val) ∧
          ∀ (A : Type uA) [Fintype A] [DecidableEq A],
            EqOn ((C.channel (hVV hq).1 (hVV hs).1).ancilla A).mapState
              ((D.channel (hVV hq).2 (hVV hs).2).ancilla A).mapState
              (statesA data K hr hw hrR q.val A) := by
  obtain ⟨V,hV,hxV,hVC,hVD,heq⟩ := C.anchor.exists_open_embedding_overlap_preimage D.anchor
    (fun q : BufferedRelativePoint f K (8*r) U => q.val) continuous_subtype_val
    C.isOpen_domain D.isOpen_domain x hx
  have hVV : V⊆C.domain∩D.domain := fun _ hy => ⟨hVC hy,hVD hy⟩
  refine ⟨V,hV,hxV,hVV,?_⟩
  intro q s hq hs
  have hA (A : Type uA) [Fintype A] [DecidableEq A] :
      EqOn ((C.channel (hVV hq).1 (hVV hs).1).ancilla A).mapState
        ((D.channel (hVV hq).2 (hVV hs).2).ancilla A).mapState
        (statesA data K hr hw hrR q.val A) :=
    C.anchor.channel_eqOn_of_embedding_eq D.anchor data hrR hscale hmicro hsmall hK hdata
      q.val s.val (hVC hq) (hVC hs) (hVD hq) (hVD hs) s.property.2
      (fun z => congrFun (heq ⟨q,hq⟩ ⟨s,hs⟩) z)
      (C.macroChannel ⟨q.val,hVC hq⟩ q.property.2)
      (D.macroChannel ⟨q.val,hVD hq⟩ q.property.2)
      (C.core ⟨q.val,hVC hq⟩ q.property.2) (D.core ⟨q.val,hVD hq⟩ q.property.2)
      (C.preserves ⟨q.val,hVC hq⟩ q.property.2).2 (D.preserves ⟨q.val,hVD hq⟩ q.property.2).2 A
  refine ⟨?_,hA⟩
  intro ρ hρ
  have he := hA PUnit.{uA+1}
    ((mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw K hr hrR
      (by linarith) q.val ρ).mp hρ)
  rw [QChannel.ancilla_addTrivialAncilla_state,QChannel.ancilla_addTrivialAncilla_state] at he
  exact QChannel.addTrivialAncilla_mapState_injective he

end ExtendibilityPaper.TameSelectedQuantumChart.Chart

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.exists_open_channel_overlap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Quantum chart overlap depends on unexpected axiom {ax}"
