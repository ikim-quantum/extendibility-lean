import ExtendibilityPaper.Quantum.TameSelectedEmbeddedReference
import ExtendibilityPaper.Quantum.TameSelectedTransport
import ExtendibilityPaper.Transport.AtlasSection

/-! The existing selected physical path transport preserves a finite correlated
reference wherever the actual selected hosts remain embedded in its one window. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedEmbeddedReferencePath
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
open TameSelectedQuantumChart Transport
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}
variable (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
variable (σ : H.RegionState U hU) (f : Point b R) (K : Set N)
variable (hr : 0<r) (hw : 8*r<R)

/-- Only the selected positive-witness host must be physically embedded. -/
def EmbeddedIn (p : Point b R) : Prop :=
  InjOn (workingSource H p (8*r) (by linarith) hw).map (selectedWitnessRegion b (8*r) K (2*r)) ∧
  (workingSource H p (8*r) (by linarith) hw).map '' selectedWitnessRegion b (8*r) K (2*r) ⊆ X₀

def reference (p : Point b R) (hp : EmbeddedIn (H:=H) (X₀:=X₀) K hr hw p) :
    QChannel (H.RegionBasis X₀ hX) (OriginalBasis (H:=H) p) :=
  (toOriginal (8*r) (by linarith) hw p).comp
    (FiniteEmbeddedWitness.toSource (workingSource H p (8*r) (by linarith) hw)
      (hp.1.mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))) hX
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))).trans hp.2))

theorem reference_mem (p : Point b R) (hp : EmbeddedIn (H:=H) (X₀:=X₀) K hr hw p)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ=(H.restriction hX hU hXU).mapState σ) :
    ((reference hX K hr hw p hp).ancilla A).mapState ρ ∈
      statesA (BallDataOn.ofFiniteState (R:=R) hU σ) K hr hw (by linarith) p A := by
  unfold statesA TameSelectedStateFamily.stateSetWithAncilla
  simp only [Set.mem_ofPred_eq,reference,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexWithAncilla
    (workingSource H p (8*r) (by linarith) hw) hp.1 hU hX hXU hp.2 σ
    (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r)) (by linarith) A ρ hρ

variable (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R)
variable (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))

/-- The physical channels are exactly the already constructed selected path
channels. The correlated reference need not extend from X₀ to U. -/
theorem path_reference
    {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s)
    (hγ : ∀t,EmbeddedIn (H:=H) (X₀:=X₀) K hr
      (MainScales.constants_working_width_lt hr hscale) (γ t).val)
    (hq : EmbeddedIn (H:=H) (X₀:=X₀) K hr (MainScales.constants_working_width_lt hr hscale) q.val)
    (hs : EmbeddedIn (H:=H) (X₀:=X₀) K hr (MainScales.constants_working_width_lt hr hscale) s.val)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ=(H.restriction hX hU hXU).mapState σ) :
    ((((TameSelectedTransport.bufferedTransport.{u,v,w,uA} (BallDataOn.ofFiniteState (R:=R) hU σ)
      f K hr hmicro hsmall hscale hK hdata).comparison γ).forward).ancilla A).mapState
      (((reference hX K hr (MainScales.constants_working_width_lt hr hscale) q.val hq).ancilla A).mapState ρ) =
      ((reference hX K hr (MainScales.constants_working_width_lt hr hscale) s.val hs).ancilla A).mapState ρ := by
  let data := BallDataOn.ofFiniteState (R:=R) hU σ
  let hm := MainScales.constants_transport_bound hr hscale
  let hw' := MainScales.constants_working_width_lt hr hscale
  let L := atlasWithAncilla data f K hr hmicro hsmall hm hK hdata A
  let Y : Set (BufferedRelativePoint f K (8*r) U) := {p | EmbeddedIn (H:=H) (X₀:=X₀) K hr hw' p.val}
  let sec : ∀p, p∈Y → statesA data K hr hw' (MainScales.constants_reference_le_data hr hscale) p.val A :=
    fun p hp => ⟨((reference hX K hr hw' p.val hp).ancilla A).mapState ρ,
      reference_mem hU hX hXU σ K hr hw' p.val hp A ρ hρ⟩
  have hsec : ∀c x y (hx : x∈Y) (hy : y∈Y) (hxc : x∈L.domain c) (hyc : y∈L.domain c),
      L.identify c hxc hyc (sec x hx)=sec y hy := by
    intro c x y hx hy hxc hyc
    let C := chosenChart.{u,v,w,uA} data f K hr hmicro hsmall hm hK hdata c
    apply Subtype.ext
    exact TameSelectedEmbeddedReference.channel_reference C.anchor hX ⟨x.val,hxc⟩
      (hx.1.mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r)))
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))).trans hx.2)
      ⟨y.val,hyc⟩
      (hy.1.mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r)))
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))).trans hy.2)
      hU hXU σ hx.1 hx.2 hy.1 hy.2
      (MainScales.reconstruction_bound hr hm) hmicro (MainScales.microscopic_bound hsmall)
      hK y.property.2 hdata (C.macroChannel ⟨x.val,hxc⟩ x.property.2)
      (C.core _ _) (C.preserves _ _) A ρ hρ
  have he := congrArg Subtype.val (L.pathAction_section sec hsec γ hγ hq hs)
  rw [←TameSelectedTransport.bufferedTransportWithAncilla_toEquiv data f K hr hmicro hsmall hscale hK hdata A γ] at he
  change (((TameSelectedTransport.bufferedTransportWithAncilla data f K hr hmicro hsmall hscale hK hdata A).comparison γ).forward).mapState _ = _ at he
  rw [TameSelectedTransport.bufferedTransportWithAncilla_forward] at he
  exact he
end ExtendibilityPaper.TameSelectedEmbeddedReferencePath

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.EmbeddedIn,
    ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.reference,
    ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.reference_mem,
    ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.path_reference] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
