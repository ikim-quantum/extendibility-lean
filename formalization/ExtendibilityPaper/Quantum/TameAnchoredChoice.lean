import ExtendibilityPaper.Quantum.TameAnchoredOverlapGeometry
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore
import ExtendibilityPaper.Quantum.TameNearbyChoice

/-! Actual anchor-chart overlap compatibility on the full information convex.
Source-sheet agreement is geometric; macro choices agree by the protected
core theorem, retaining arbitrary spectator correlations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameMacroRecovery TameNearbyBidirectional ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}


variable {p p' : Point b R} {hr : 0<r} {hw : 8*r<R}

/-- The anchor's genuine common-core geometry protects every target depth-five
source point inside the input depth-three cut. -/
theorem embedding_deep_core (a : Anchor p hr hw) (q s : a.domain) :
    (a.embedding (H:=H) q s).map '' (original b (3*r) '' deepOriginal s.val.collar (5*r)) ⊆
      cut q.val (8*r) (-3*r) := by
  have h := anchoredTransition_deep_core a.map Subtype.val
    (original b (8*r) '' deepOriginal p.collar (4*r))
    (fun q => (a.closed_map q).injective) a.deep_inside a.deep_cover hr a.cover a.height q s
  have hc : cut q.val (8*r) (-3*r) = original b (8*r) '' deepOriginal q.val.collar (3*r) := by
    simpa only [neg_mul] using TameCoreReadout.cut_eq_original_image q.val (8*r) (3*r)
      (by linarith) hw (by linarith) (by linarith)
  rw [hc]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm,heq⟩ := h ⟨x,hx,rfl⟩
  refine ⟨m,hm,?_⟩
  change original b (8*r) m = inclusion (by linarith : 4*r≤8*r)
    (anchoredTransition a.map hr a.cover a.height q s x)
  rw [← heq]
  rfl

/-- Once the actual source maps agree, independently chosen admissible macro
channels induce the same full-IC action. The deep inclusion is proved above. -/
theorem channel_eqOn_of_embedding_eq (a : Anchor p hr hw) (a' : Anchor p' hr hw)
    (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (q s : Point b R) (hqa : q∈a.domain) (hsa : s∈a.domain)
    (hqa' : q∈a'.domain) (hsa' : s∈a'.domain) (hsbuffer : s.HasDataBuffer U (8*r))
    (heq : ∀x, (a.embedding (H:=H) ⟨q,hqa⟩ ⟨s,hsa⟩).map x =
      (a'.embedding (H:=H) ⟨q,hqa'⟩ ⟨s,hsa'⟩).map x)
    (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) q) (Host (H:=H) q hr hw))
    (h₁ : MacroCore.{u,v,w,uA} q Ψ₁) (h₂ : MacroCore.{u,v,w,uA} q Ψ₂)
    (hw₁ : MacroPreservesA.{u,v,w,uA} data hrR q Ψ₁)
    (hw₂ : MacroPreservesA.{u,v,w,uA} data hrR q Ψ₂)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    EqOn ((a.channel ⟨q,hqa⟩ ⟨s,hsa⟩ Ψ₁).ancilla A).mapState
      ((a'.channel ⟨q,hqa'⟩ ⟨s,hsa'⟩ Ψ₂).ancilla A).mapState (statesA data hr hw hrR q A) := by
  have he := TameNearbyChoice.comparison_congr
    (a.embedding (H:=H) ⟨q,hqa⟩ ⟨s,hsa⟩) (a.embedding_witness _ _)
    (a'.embedding (H:=H) ⟨q,hqa'⟩ ⟨s,hsa'⟩) (a'.embedding_witness _ _) heq Ψ₂
  change a.channel ⟨q,hqa⟩ ⟨s,hsa⟩ Ψ₂ = a'.channel ⟨q,hqa'⟩ ⟨s,hsa'⟩ Ψ₂ at he
  rw [← he]
  exact TameNearbyChoice.comparison_eqOn_of_macroPreserves
    (a.embedding ⟨q,hqa⟩ ⟨s,hsa⟩) (a.embedding_witness _ _) data hrR hscale hmicro hsmall
    hsbuffer hdata (a.embedding_closed _ _).isEmbedding (by linarith)
    (a.embedding_deep_core _ _) Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A

/-- Every actual chart overlap has an open square of compatible quantum
comparisons. The neighborhood precedes all macro choices and spectators. -/
theorem exists_open_channel_overlap (a : Anchor p hr hw) (a' : Anchor p' hr hw)
    (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (x : Point b R) (hx : x∈a.domain∩a'.domain) :
    ∃ V : Set (Point b R), IsOpen V ∧ x∈V ∧
      ∃ (hVa : V⊆a.domain) (hVa' : V⊆a'.domain),
        ∀ q s : V, s.val.HasDataBuffer U (8*r) →
          ∀ (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val hr hw)),
            MacroCore.{u,v,w,uA} q.val Ψ₁ → MacroCore.{u,v,w,uA} q.val Ψ₂ →
            MacroPreservesA.{u,v,w,uA} data hrR q.val Ψ₁ →
            MacroPreservesA.{u,v,w,uA} data hrR q.val Ψ₂ →
            ∀ (A : Type uA) [Fintype A] [DecidableEq A],
              EqOn ((a.channel ⟨q.val,hVa q.property⟩ ⟨s.val,hVa s.property⟩ Ψ₁).ancilla A).mapState
                ((a'.channel ⟨q.val,hVa' q.property⟩ ⟨s.val,hVa' s.property⟩ Ψ₂).ancilla A).mapState
                (statesA data hr hw hrR q.val A) := by
  obtain ⟨V,hV,hxV,hVa,hVa',heq⟩ := a.exists_open_embedding_overlap (H:=H) a' x hx
  refine ⟨V,hV,hxV,hVa,hVa',?_⟩
  intro q s hs Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A _ _
  exact channel_eqOn_of_embedding_eq a a' data hrR hscale hmicro hsmall hdata q.val s.val
    (hVa q.property) (hVa s.property) (hVa' q.property) (hVa' s.property) hs
    (fun z => congrFun (heq q s) z) Ψ₁ Ψ₂ h₁ h₂ hw₁ hw₂ A

end ExtendibilityPaper.TameAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_deep_core,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.channel_eqOn_of_embedding_eq,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_channel_overlap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
