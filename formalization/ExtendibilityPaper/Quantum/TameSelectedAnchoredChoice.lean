import ExtendibilityPaper.Quantum.TameSelectedAnchoredCorePreservation
import ExtendibilityPaper.Quantum.TameSelectedAnchoredOverlapGeometry
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore
import ExtendibilityPaper.Quantum.TameSelectedNearbyChoice

/-! Actual anchor-chart overlap compatibility on the full information convex.
Source-sheet agreement is geometric; macro choices agree by the protected
core theorem, retaining arbitrary spectator correlations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedMacroRecovery TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}


variable {K : Set N}
variable {p p' : Point b R} {hr : 0<r} {hw : 8*r<R}

/-- The anchor's genuine common-core geometry protects every target depth-five
source point inside the input depth-three cut. -/
theorem embedding_deep_core (a : Anchor p K hr hw) (q s : a.domain) :
    (a.embedding (H:=H) q s).map '' (original b (3*r) '' selectedDeepOriginal s.val.collar K (5*r)) ⊆
      cut q.val (8*r) K (-3*r) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact TameSelectedAnchoredCoreReadout.hostOriginal_core_protected (H:=H) a q s
    ⟨x,(TameSelectedAnchoredCoreReadout.sourceCore_sandwich a s).1 hx,rfl⟩

/-- Once the actual source maps agree, independently chosen admissible macro
channels induce the same full-IC action. The deep inclusion is proved above. -/
theorem channel_eqOn_of_embedding_eq (a : Anchor p K hr hw) (a' : Anchor p' K hr hw)
    (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (q s : Point b R) (hqa : q∈a.domain) (hsa : s∈a.domain)
    (hqa' : q∈a'.domain) (hsa' : s∈a'.domain) (hsbuffer : s.HasDataBuffer U (8*r))
    (heq : ∀x, (a.embedding (H:=H) ⟨q,hqa⟩ ⟨s,hsa⟩).map x =
      (a'.embedding (H:=H) ⟨q,hqa'⟩ ⟨s,hsa'⟩).map x)
    (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) q) (Host (H:=H) q K hr hw))
    (h₁ : MacroCore.{u,v,w,uA} q K Ψ₁) (h₂ : MacroCore.{u,v,w,uA} q K Ψ₂)
    (hw₁ : MacroPreservesA.{u,v,w,uA} data K hrR q Ψ₁)
    (hw₂ : MacroPreservesA.{u,v,w,uA} data K hrR q Ψ₂)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    EqOn ((a.channel ⟨q,hqa⟩ ⟨s,hsa⟩ Ψ₁).ancilla A).mapState
      ((a'.channel ⟨q,hqa'⟩ ⟨s,hsa'⟩ Ψ₂).ancilla A).mapState (statesA data K hr hw hrR q A) := by
  have he := TameSelectedNearbyChoice.comparison_congr
    (a.embedding (H:=H) ⟨q,hqa⟩ ⟨s,hsa⟩) (a.embedding_witness _ _)
    (a'.embedding (H:=H) ⟨q,hqa'⟩ ⟨s,hsa'⟩) (a'.embedding_witness _ _) heq Ψ₂
  change a.channel ⟨q,hqa⟩ ⟨s,hsa⟩ Ψ₂ = a'.channel ⟨q,hqa'⟩ ⟨s,hsa'⟩ Ψ₂ at he
  rw [← he]
  exact TameSelectedNearbyChoice.comparison_eqOn_of_macroPreserves
    (a.embedding ⟨q,hqa⟩ ⟨s,hsa⟩) (a.embedding_witness _ _) data hrR hscale hmicro hsmall hK
    hsbuffer hdata (a.embedding_closed _ _).isEmbedding (by linarith)
    (a.embedding_deep_core _ _) Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A

/-- Every pulled-back chart overlap has an open square of compatible quantum
comparisons. The neighborhood is selected before macro channels or spectators. -/
theorem exists_open_channel_overlap_preimage
    (a : Anchor p K hr hw) (a' : Anchor p' K hr hw)
    (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {X : Type*} [TopologicalSpace X] (f : X → Point b R) (hf : Continuous f)
    (ha : IsOpen (f ⁻¹' a.domain)) (ha' : IsOpen (f ⁻¹' a'.domain))
    (x : X) (hx : f x ∈ a.domain ∩ a'.domain) :
    ∃ V : Set X, IsOpen V ∧ x∈V ∧
      ∃ (hVa : V⊆f ⁻¹' a.domain) (hVa' : V⊆f ⁻¹' a'.domain),
        ∀ q s : V, (f s.val).HasDataBuffer U (8*r) →
          ∀ (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) (f q.val)) (Host (H:=H) (f q.val) K hr hw)),
            MacroCore.{u,v,w,uA} (f q.val) K Ψ₁ → MacroCore.{u,v,w,uA} (f q.val) K Ψ₂ →
            MacroPreservesA.{u,v,w,uA} data K hrR (f q.val) Ψ₁ →
            MacroPreservesA.{u,v,w,uA} data K hrR (f q.val) Ψ₂ →
            ∀ (A : Type uA) [Fintype A] [DecidableEq A],
              EqOn ((a.channel ⟨f q.val,hVa q.property⟩ ⟨f s.val,hVa s.property⟩ Ψ₁).ancilla A).mapState
                ((a'.channel ⟨f q.val,hVa' q.property⟩ ⟨f s.val,hVa' s.property⟩ Ψ₂).ancilla A).mapState
                (statesA data K hr hw hrR (f q.val) A) := by
  obtain ⟨V,hV,hxV,hVa,hVa',heq⟩ :=
    a.exists_open_embedding_overlap_preimage (H:=H) a' f hf ha ha' x hx
  refine ⟨V,hV,hxV,hVa,hVa',?_⟩
  intro q s hs Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A _ _
  exact channel_eqOn_of_embedding_eq a a' data hrR hscale hmicro hsmall hK hdata (f q.val) (f s.val)
    (hVa q.property) (hVa s.property) (hVa' q.property) (hVa' s.property) hs
    (fun z => congrFun (heq q s) z) Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A

/-- On the fixed stationary parameter class, overlaps preserve the actual
selected information-convex action uniformly over all correlated spectators. -/
theorem exists_open_channel_overlap
    (a : Anchor p K hr hw) (a' : Anchor p' K hr hw)
    (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (f : Point b R) (hp : p∈stationaryRegion f K) (hp' : p'∈stationaryRegion f K)
    (x : stationaryRegion f K) (hx : x.val∈a.domain∩a'.domain) :
    ∃ V : Set (stationaryRegion f K), IsOpen V ∧ x∈V ∧
      ∃ (hVa : V⊆Subtype.val ⁻¹' a.domain) (hVa' : V⊆Subtype.val ⁻¹' a'.domain),
        ∀ q s : V, s.val.val.HasDataBuffer U (8*r) →
          ∀ (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) q.val.val) (Host (H:=H) q.val.val K hr hw)),
            MacroCore.{u,v,w,uA} q.val.val K Ψ₁ → MacroCore.{u,v,w,uA} q.val.val K Ψ₂ →
            MacroPreservesA.{u,v,w,uA} data K hrR q.val.val Ψ₁ →
            MacroPreservesA.{u,v,w,uA} data K hrR q.val.val Ψ₂ →
            ∀ (A : Type uA) [Fintype A] [DecidableEq A],
              EqOn ((a.channel ⟨q.val.val,hVa q.property⟩ ⟨s.val.val,hVa s.property⟩ Ψ₁).ancilla A).mapState
                ((a'.channel ⟨q.val.val,hVa' q.property⟩ ⟨s.val.val,hVa' s.property⟩ Ψ₂).ancilla A).mapState
                (statesA data K hr hw hrR q.val.val A) :=
  exists_open_channel_overlap_preimage a a' data hrR hscale hmicro hsmall hK hdata
    Subtype.val continuous_subtype_val (a.isOpen_preimage_stationaryRegion f hp)
    (a'.isOpen_preimage_stationaryRegion f hp') x hx

end ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.embedding_deep_core,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_eqOn_of_embedding_eq,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_channel_overlap_preimage,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_channel_overlap] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
