import ExtendibilityPaper.Quantum.TameSelectedTransportAtlasAncilla
import ExtendibilityPaper.Quantum.TameRelativeAnchorStationary
import ExtendibilityPaper.Quantum.TameRelativePointBridge
import ExtendibilityPaper.Transport.AtlasPullback

/-! The actual selected comparison atlas preserves the canonical full
closed-radius reference readout. Local preservation is proved for the same
chosen charts and physical macro channels, before any prescribed marginal.
The faithful relative parameter space is related by a literal homeomorphism;
no source point, exterior witness, or spectator correlation is discarded. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeAtlas
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameSelectedQuantumChart TameSelectedAnchoredChannel Transport

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- The chosen selected atlas locally preserves the full joint reference
collar readout. The smaller germ changes no chart, channel, or state family. -/
theorem locallyPreservesReadout (F : Reference b R fixed) (data : BallDataOn H U R)
    (hr : 0 < r) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hmain : r ≤ MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A] :
    ((atlasWithAncilla (H:=H) (b:=b) data F.base fixed hr hmicro hsmall hmain
      F.fixed_clopen hdata A).pullback (TameRelativePointBridge.buffered F (8*r) U)
        (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous).LocallyPreservesReadout
      (fun p ρ => ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState ρ.val) := by
  intro x
  let e := TameRelativePointBridge.bufferedHomeomorph F (8*r) U
  let C := chosenChart.{u,v,w,uA} data F.base fixed hr hmicro hsmall hmain F.fixed_clopen hdata (e x)
  obtain ⟨B,hB,hxB,hpres⟩ := C.anchor.exists_open_reference_readout_germ (H:=H) F x.val
  let D : Set (BufferedRegion F (8*r) U) := e ⁻¹' C.domain
  have hD : IsOpen D := C.isOpen_domain.preimage e.continuous
  have hxD : x ∈ D := C.mem_domain
  let j : D → C.anchor.domain := fun q => ⟨q.val.val.val,q.property⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let V : Set (BufferedRegion F (8*r) U) := Subtype.val '' (j ⁻¹' B)
  have hV : IsOpen V := hD.isOpenEmbedding_subtypeVal.isOpenMap _ (hB.preimage hj)
  have hxV : x ∈ V := ⟨⟨x,hxD⟩,hxB,rfl⟩
  have hVD : V ⊆ D := by rintro q ⟨qD,_,rfl⟩; exact qD.property
  have hVB (q : BufferedRegion F (8*r) U) (hq : q ∈ V) :
      (⟨q.val.val,hVD hq⟩ : C.anchor.domain) ∈ B := by
    have hqa := hVD hq
    obtain ⟨qD,hqD,heq⟩ := hq
    have he : j qD = (⟨q.val.val,hqa⟩ : C.anchor.domain) := by
      apply Subtype.ext
      exact congrArg (fun z : BufferedRegion F (8*r) U => z.val.val) heq
    exact he ▸ hqD
  have hVdomain : V ⊆
      ((atlasWithAncilla (H:=H) (b:=b) data F.base fixed hr hmicro hsmall hmain
        F.fixed_clopen hdata A).pullback (TameRelativePointBridge.buffered F (8*r) U)
          e.continuous).domain (e x) := hVD
  refine ⟨e x,V,hV,hxV,hVdomain,?_⟩
  intro y z hy hz ρ
  change ((TameRelativeStateFamily.readout H F z.val).ancilla A).mapState
    (((C.channel (hVdomain hy) (hVdomain hz)).ancilla A).mapState ρ.val) = _
  exact hpres ⟨y.val.val,hVD hy⟩ ⟨z.val.val,hVD hz⟩ (hVB y hy) (hVB z hz)
    (C.macroChannel ⟨y.val.val,hVD hy⟩ y.property)
    (C.core ⟨y.val.val,hVD hy⟩ y.property) A ρ.val

/-- The original selected path channels preserve the canonical joint
closed-collar readout on the faithful buffered relative parameter space.
Only readout germs are used; the existing path subdivision is unchanged. -/
theorem quantumPullback_preservesReadout (F : Reference b R fixed) (data : BallDataOn H U R)
    (hr : 0 < r) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hmain : r ≤ MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A] :
    (((atlasWithAncilla (H:=H) (b:=b) data F.base fixed hr hmicro hsmall hmain
        F.fixed_clopen hdata A).quantumHomotopyTransport
      (atlasRepresentativeWithAncilla data F.base fixed hr hmicro hsmall hmain F.fixed_clopen hdata A)
      (atlasRepresentativeWithAncilla_toEquiv data F.base fixed hr hmicro hsmall hmain
        F.fixed_clopen hdata A)).pullback (TameRelativePointBridge.buffered F (8*r) U)
          (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous).PreservesReadout
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  (atlasWithAncilla (H:=H) (b:=b) data F.base fixed hr hmicro hsmall hmain
    F.fixed_clopen hdata A).quantumPullback_preservesReadout
    (atlasRepresentativeWithAncilla data F.base fixed hr hmicro hsmall hmain F.fixed_clopen hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data F.base fixed hr hmicro hsmall hmain
      F.fixed_clopen hdata A)
    (TameRelativePointBridge.buffered F (8*r) U)
    (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous
    (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A)
    (locallyPreservesReadout F data hr hmicro hsmall hmain hdata A)

end ExtendibilityPaper.TameRelativeAtlas

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeAtlas.locallyPreservesReadout,
      ``ExtendibilityPaper.TameRelativeAtlas.quantumPullback_preservesReadout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
