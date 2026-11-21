import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportSeparated

/-! The correlated joint sector of two separated material annuli at the prescribed scale. -/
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


/-- The Section 7 comparison preserves the literal correlated readout on the two original annuli whenever their separation exceeds sixteen working scales. -/
theorem separated_material_joint_transport_at_scale (p : Bool → P → Point b R) (q : P → Point bH R)
    (hp : ∀ i,Continuous (p i)) (hq : Continuous q) (j : Bool → C(P × M,MH))
    (hj : ∀ i t x, (q t).f.map (j i (t,x))=(p i t).f.map x)
    (hi : ∀ i t, Function.Injective (p i t).f.map)
    (hTube : ∀ i t, InjOn (normalTube (p i t).f (p i t).normal) (univ ×ˢ Ioo (-R) R))
    {r : ℝ} (hr : 0<r)
    (hs : ∀ t x y, 16*r<dist ((p false t).f.map x) ((p true t).f.map y))
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (hm : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
      (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)) :
      ∃ Y : Family (b:=MaterialSum.boundary b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        Y.point=(fun t => MaterialSum.point (fun i => p i t)) ∧
        (∀ t i x, Y.occurrence (t,MaterialSum.tag i x)=j i (t,x)) ∧
        (∀ t, Y.visibleImage t=original bH (8*r) ''
          (range (fun x => j false (t,x)) ∪ range (fun x => j true (t,x)))) ∧
        ∃ C : ChannelIso
          (jointAt hU t₀ hscale hU σ Subset.rfl Y) (jointAt hU t₁ hscale hU σ Subset.rfl Y),
          C.forward=materialForward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata ∧
          C.backward=materialBackward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata := by
  let J : C(P × (M⊕M),MH) :=
    ⟨fun z => MaterialSum.merge (fun i x => j i (z.1,x)) z.2,
      MaterialSum.continuous_merge (fun i => (j i).continuous)⟩
  have horig (t : P) (i : Bool) (x : M) : J (t,MaterialSum.tag i x)=j i (t,x) :=
    MaterialSum.merge_tag (fun i x => j i (t,x)) i x
  have hw := MainScales.constants_working_width_lt hr hscale
  obtain ⟨Y,hP,hJ,C,hF,hB⟩ := material_joint_transport_at_scale
    (fun t => MaterialSum.point (fun i => p i t)) q (MaterialSum.continuous_point p hp) hq J (by
      intro t z
      obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj z
      rw [horig,hj]
      exact (MaterialSum.merge_tag (fun i => (p i t).f.map) i x).symm) hr
    (fun t => MaterialSum.embedded_separated_union (fun i => p i t) (by positivity)
      (fun i => (embedded_completion_of_normalTube (p i t) (hi i t) (hTube i t) (by positivity) hw).injective)
      (fun x y => by linarith [hs t x y])) hscale t₀ t₁ γ U guard H hU σ micro hm hsmall hdata
  refine ⟨Y,hP,fun t i x => hJ ▸ horig t i x,?_,C,hF,hB⟩
  intro t
  rw [visibleImage_material,hJ]
  apply congrArg (fun S => original bH (8*r) '' S)
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj z
    change J (t,MaterialSum.tag i x)∈_
    rw [horig]
    cases i
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨MaterialSum.tag false x,horig t false x⟩
    · exact ⟨MaterialSum.tag true x,horig t true x⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum.continuous_point,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum.embedded_separated_union,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.separated_material_joint_transport_at_scale] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
