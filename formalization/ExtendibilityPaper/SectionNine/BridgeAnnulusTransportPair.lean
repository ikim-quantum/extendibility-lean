import ExtendibilityPaper.SectionNine.BridgeAnnulusTransport

/-! Two moving material annuli and their actual bridge partial traces. -/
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

/-- The visible subsystem consists precisely of the material occurrence labels. -/
theorem visibleImage_material {r : ℝ} {hr : 0 < r} {hw : 8*r<R}
    {f : Point bH R} {U X : Set (Ambient d)} {KH : Set NH} {K : Set N}
    {host : P → BufferedRelativePoint f KH (8*r) U} {H : AmbientSpinSystem.{0,u} (Ambient d)}
    (Y : Family (b:=b) (H:=H) (X₀:=X) (hr:=hr) (hw:=hw) host K) (t : P) :
    Y.visibleImage t = original bH (8*r) '' range (fun x => Y.occurrence (t,x)) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(Y.large_original t x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,Y.large_original t x⟩

/-- On a common positive range of scales the Section 7 channel compares the
two separate vacuum-marginal conditions of Proposition 9.5. Disjointness is
required only in the material host labels at the two endpoints. -/
theorem exists_material_separate_transport (p : Bool → P → Point b R) (q : P → Point bH R)
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) (j : Bool → C(P × M,MH))
    (hj : ∀ i t x, (q t).f.map (j i (t,x))=(p i t).f.map x)
    (hi : ∀ i t, Function.Injective (p i t).f.map) (hR : 0<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ r (hr : 0<r) (_ : 8*r≤ε)
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (_ : Disjoint (range (fun x => j false (t₀,x))) (range (fun x => j true (t₀,x))))
      (_ : Disjoint (range (fun x => j false (t₁,x))) (range (fun x => j true (t₁,x))))
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (_ : 0<micro) (_ : micro ≤ (MainScales.constants d).microscopic*r)
      (_ : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)),
      ∃ Y : Bool → Family (b:=b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        (∀ i, (Y i).point=p i ∧ (Y i).occurrence=j i) ∧
        ∃ (h₀ : Disjoint ((Y false).visibleImage t₀) ((Y true).visibleImage t₀))
          (h₁ : Disjoint ((Y false).visibleImage t₁) ((Y true).visibleImage t₁)),
          Nonempty (ChannelIso
            (separateAt t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₀)
            (separateAt t₁ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₁)) := by
  choose e he heR hall using fun i =>
    exists_material_readout.{u} (p i) q (hp i) hq (j i) (hj i) (hi i) hR
  refine ⟨min (e false) (e true),lt_min (he _) (he _),(min_le_left _ _).trans_lt (heR _),?_⟩
  intro r hr h8 hscale t₀ t₁ γ h₀ h₁ U guard H hU σ micro hm hsmall hdata
  have hh (i : Bool) : 8*r ≤ e i := by
    cases i
    · exact h8.trans (min_le_left _ _)
    · exact h8.trans (min_le_right _ _)
  choose Y hP hJ using fun i => hall i r hr (hh i)
    (MainScales.constants_working_width_lt hr hscale) t₀ U guard H
  have hd (t : P) (h : Disjoint (range (fun x => j false (t,x))) (range (fun x => j true (t,x)))) :
      Disjoint ((Y false).visibleImage t) ((Y true).visibleImage t) := by
    rw [visibleImage_material,visibleImage_material,hJ false,hJ true]
    exact Set.disjoint_image_of_injective (original_injective _ _) h
  refine ⟨Y,fun i => ⟨hP i,hJ i⟩,hd t₀ h₀,hd t₁ h₁,⟨?_⟩⟩
  exact sigmaSeparateComparison t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y
    (continuous_materialHost hq t₀ guard) hm hsmall isClopen_empty (fun _ => isClopen_empty)
    hdata γ (hd t₀ h₀) (hd t₁ h₁)

/-- A physically embedded whole material region (in particular a separated
annular union) transports a single correlated reference density. -/
theorem exists_material_joint_transport (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    (hi : ∀ t, Function.Injective (p t).f.map) (hR : 0<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ r (hr : 0<r) (_ : 8*r≤ε)
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (_ : 0<micro) (_ : micro ≤ (MainScales.constants d).microscopic*r)
      (_ : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)),
      ∃ Y : Family (b:=b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        Y.point=p ∧ Y.occurrence=j ∧ Nonempty (ChannelIso
          (jointAt hU t₀ hscale hU σ Subset.rfl Y) (jointAt hU t₁ hscale hU σ Subset.rfl Y)) := by
  obtain ⟨ε,he,heR,hall⟩ := exists_material_readout.{u} p q hp hq j hj hi hR
  refine ⟨ε,he,heR,?_⟩
  intro r hr h8 hscale t₀ t₁ γ U guard H hU σ micro hm hsmall hdata
  obtain ⟨Y,hp,hj⟩ := hall r hr h8 (MainScales.constants_working_width_lt hr hscale) t₀ U guard H
  exact ⟨Y,hp,hj,⟨sigmaJointComparison hU t₀ hscale hU σ Subset.rfl Y
    (continuous_materialHost hq t₀ guard) hm hsmall isClopen_empty isClopen_empty hdata γ⟩⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.MovingAnnuli.occurrence_deep,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.exists_material_readout,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.exists_material_separate_transport,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.exists_material_joint_transport] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
