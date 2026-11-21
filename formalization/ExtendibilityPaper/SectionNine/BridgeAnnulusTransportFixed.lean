import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportPair
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportEmbedded

/-! Proposition 9.5 at the prescribed scale, with the forward and reverse
channels explicitly identified with the host's Section 7 transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar TameSelectedQuantumChart
open Geometry.MicroRecipe
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath
universe u v w vH wH
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]


section Channels
variable {r micro : ℝ} (q : P → Point bH R) (hq : Continuous q) (t₀ t₁ : P) (γ : Path t₀ t₁)
    (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hr : 0<r) (hm : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))

include hq in
/-- Forward bridge transport in the physical visible-source coordinates. -/
def materialForward :=
  let C := (TameSelectedTransport.bufferedTransport.{u,vH,wH,0}
    (BallDataOn.ofFiniteState (R:=R) hU σ) (q t₀) ∅ hr hm hsmall hscale isClopen_empty hdata).comparison
      (γ.map (continuous_materialHost hq t₀ guard))
  let hw := MainScales.constants_working_width_lt hr hscale
  ((fromOriginal (H:=H) (8*r) (by positivity) hw (q t₁)).comp C.forward).comp
    (toOriginal (H:=H) (8*r) (by positivity) hw (q t₀))

include hq in
/-- Reverse bridge transport in the same physical coordinates. -/
def materialBackward :=
  let C := (TameSelectedTransport.bufferedTransport.{u,vH,wH,0}
    (BallDataOn.ofFiniteState (R:=R) hU σ) (q t₀) ∅ hr hm hsmall hscale isClopen_empty hdata).comparison
      (γ.map (continuous_materialHost hq t₀ guard))
  let hw := MainScales.constants_working_width_lt hr hscale
  (fromOriginal (H:=H) (8*r) (by positivity) hw (q t₀)).comp
    (C.backward.comp (toOriginal (H:=H) (8*r) (by positivity) hw (q t₁)))

end Channels

/-- Proposition 9.5 for the two separate material annuli with embedded normal tubes. -/
theorem material_separate_transport_at_scale (p : Bool → P → Point b R) (q : P → Point bH R)
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) (j : Bool → C(P × M,MH))
    (hj : ∀ i t x, (q t).f.map (j i (t,x))=(p i t).f.map x)
    (hi : ∀ i t, Function.Injective (p i t).f.map)
    (hTube : ∀ i t, InjOn (normalTube (p i t).f (p i t).normal) (univ ×ˢ Ioo (-R) R))
    {r : ℝ} (hr : 0<r)
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (h₀ : Disjoint (range (fun x => j false (t₀,x))) (range (fun x => j true (t₀,x))))
      (h₁ : Disjoint (range (fun x => j false (t₁,x))) (range (fun x => j true (t₁,x))))
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (hm : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
      (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)) :
      ∃ Y : Bool → Family (b:=b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        (∀ i, (Y i).point=p i ∧ (Y i).occurrence=j i) ∧
        ∃ (h₀ : Disjoint ((Y false).visibleImage t₀) ((Y true).visibleImage t₀))
          (h₁ : Disjoint ((Y false).visibleImage t₁) ((Y true).visibleImage t₁)),
          ∃ C : ChannelIso
            (separateAt t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₀)
            (separateAt t₁ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₁),
            C.forward=materialForward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata ∧
            C.backward=materialBackward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata := by
  have hw := MainScales.constants_working_width_lt hr hscale
  choose Y hP hJ using fun i => material_readout_at_scale (p i) q (hp i) hq (j i) (hj i) hr hw
    (fun t => (embedded_completion_of_normalTube (p i t) (hi i t) (hTube i t) (by positivity) hw).injective) t₀ U guard H
  have hd (t : P) (h : Disjoint (range (fun x => j false (t,x))) (range (fun x => j true (t,x)))) :
      Disjoint ((Y false).visibleImage t) ((Y true).visibleImage t) := by
    rw [visibleImage_material,visibleImage_material,hJ false,hJ true]
    exact Set.disjoint_image_of_injective (original_injective _ _) h
  exact ⟨Y,fun i => ⟨hP i,hJ i⟩,hd t₀ h₀,hd t₁ h₁,
    sigmaSeparateComparison t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y
      (continuous_materialHost hq t₀ guard) hm hsmall isClopen_empty (fun _ => isClopen_empty)
      hdata γ (hd t₀ h₀) (hd t₁ h₁),rfl,rfl⟩

/-- The single correlated density of the entire separated material union is transported by the very same channels. -/
theorem material_joint_transport_at_scale (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    {r : ℝ} (hr : 0<r)
    (hi : ∀ t, Function.Injective ((p t).completedMap (8*r)))
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (hm : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
      (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)) :
      ∃ Y : Family (b:=b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        Y.point=p ∧ Y.occurrence=j ∧ ∃ C : ChannelIso
          (jointAt hU t₀ hscale hU σ Subset.rfl Y) (jointAt hU t₁ hscale hU σ Subset.rfl Y),
          C.forward=materialForward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata ∧
          C.backward=materialBackward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata := by
  obtain ⟨Y,hP,hJ⟩ := material_readout_at_scale p q hp hq j hj hr
    (MainScales.constants_working_width_lt hr hscale) hi t₀ U guard H
  exact ⟨Y,hP,hJ,sigmaJointComparison hU t₀ hscale hU σ Subset.rfl Y
    (continuous_materialHost hq t₀ guard) hm hsmall isClopen_empty isClopen_empty hdata γ,rfl,rfl⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.MovingAnnuli.exists_prescribed_width_lift,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.embedded_completion_of_normalTube,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.material_readout_at_scale,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.material_separate_transport_at_scale,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.material_joint_transport_at_scale] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
