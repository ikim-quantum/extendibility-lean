import ExtendibilityPaper.Quantum.TameStateFamilyWidth

/-! Width changes commute with literal readout of every visible source subset. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameStateFamily
open Geometry Geometry.TameParameterSpace ImmersedConstraints FiniteSystem
universe u v w

private theorem restriction_reindex_cast
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : α → Type*) (K : β → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
    [∀i,Fintype (K i)] [∀i,DecidableEq (K i)]
    {s s' a : Finset α} {t t' b : Finset β}
    (hs : s = s') (ht : t = t') (ha : a ⊆ s) (hb : b ⊆ t)
    (e : Basis H s ≃ Basis K t) (e₀ : Basis H a ≃ Basis K b)
    (hnat : ∀ X : Operator (Basis H s),
      (restriction (H:=K) hb).toLinearMap ((QChannel.reindex e).toLinearMap X) =
        (QChannel.reindex e₀).toLinearMap ((restriction (H:=H) ha).toLinearMap X))
    (X : Operator (Basis H s')) :
    (restriction (H:=K) (ht ▸ hb)).toLinearMap
        ((QChannel.reindex (cast (by rw [hs,ht]) e)).toLinearMap X) =
      (QChannel.reindex e₀).toLinearMap ((restriction (H:=H) (hs ▸ ha)).toLinearMap X) := by
  cases hs
  cases ht
  exact hnat X

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {a c : ℝ} (ha : 0 ≤ a) (haR : a < R) (hc : 0 ≤ c) (hcR : c < R)


theorem widthSubsetReadout_fromOriginal (p : Point b R) (hac : a ≤ c)
    (V : Set (WorkingCollar.Completion b a)) (hV : V ⊆ WorkingCollar.visibleRegion b a)
    (hVc : (widthEmbedding (H:=H) ha haR hc hcR p hac).map '' V ⊆
      WorkingCollar.visibleRegion b c)
    (X : Operator (OriginalBasis (H:=H) p)) :
    ((widthEmbedding (H:=H) ha haR hc hcR p hac).fromTarget V).toLinearMap
      (((workingSource H p c hc hcR).restriction hVc).toLinearMap
        ((fromOriginal c hc hcR p).toLinearMap X)) =
    ((workingSource H p a ha haR).restriction hV).toLinearMap
      ((fromOriginal a ha haR p).toLinearMap X) := by
  let s := workingSource H p a ha haR
  let t := workingSource H p c hc hcR
  let e := widthEmbedding (H:=H) ha haR hc hcR p hac
  have h := restriction_reindex_cast s.localBasis t.localBasis rfl
    (congrArg t.regionSites (WorkingCollar.inclusion_image_visibleRegion b hac))
    (s.regionSites_mono hV) (t.regionSites_mono (image_mono hV))
    (e.basisEquiv (WorkingCollar.visibleRegion b a)) (e.basisEquiv V)
    (fun Y => e.restriction_toTarget hV Y)
    ((fromOriginal a ha haR p).toLinearMap X)
  change (t.restriction hVc).toLinearMap
    ((widthVisibleChannel ha haR hc hcR p hac).toLinearMap
      ((fromOriginal a ha haR p).toLinearMap X)) =
    (e.toTarget V).toLinearMap ((s.restriction hV).toLinearMap
      ((fromOriginal a ha haR p).toLinearMap X)) at h
  rw [widthVisibleChannel_fromOriginal] at h
  have hh := congrArg (e.fromTarget V).toLinearMap h
  rw [SourceEmbedding.fromTarget_toTarget] at hh
  exact hh

theorem widthSubsetReadout_fromOriginal_ancilla (p : Point b R) (hac : a ≤ c)
    (V : Set (WorkingCollar.Completion b a)) (hV : V ⊆ WorkingCollar.visibleRegion b a)
    (hVc : (widthEmbedding (H:=H) ha haR hc hcR p hac).map '' V ⊆
      WorkingCollar.visibleRegion b c)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × OriginalBasis (H:=H) p)) :
    (((widthEmbedding (H:=H) ha haR hc hcR p hac).fromTarget V).ancilla A).toLinearMap
      ((((workingSource H p c hc hcR).restriction hVc).ancilla A).toLinearMap
        (((fromOriginal c hc hcR p).ancilla A).toLinearMap X)) =
    (((workingSource H p a ha haR).restriction hV).ancilla A).toLinearMap
      (((fromOriginal a ha haR p).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (widthSubsetReadout_fromOriginal ha haR hc hcR p hac V hV hVc
    (Matrix.bipartiteBlock X i j)) x) y

theorem widthSubsetReadout_fromOriginal_ancilla_state (p : Point b R) (hac : a ≤ c)
    (V : Set (WorkingCollar.Completion b a)) (hV : V ⊆ WorkingCollar.visibleRegion b a)
    (hVc : (widthEmbedding (H:=H) ha haR hc hcR p hac).map '' V ⊆
      WorkingCollar.visibleRegion b c)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((widthEmbedding (H:=H) ha haR hc hcR p hac).fromTarget V).ancilla A).mapState
      ((((workingSource H p c hc hcR).restriction hVc).ancilla A).mapState
        (((fromOriginal c hc hcR p).ancilla A).mapState ρ)) =
    (((workingSource H p a ha haR).restriction hV).ancilla A).mapState
      (((fromOriginal a ha haR p).ancilla A).mapState ρ) := by
  apply QState.ext
  exact widthSubsetReadout_fromOriginal_ancilla ha haR hc hcR p hac V hV hVc A ρ.val

end ExtendibilityPaper.TameStateFamily
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameStateFamily.widthSubsetReadout_fromOriginal,
      ``ExtendibilityPaper.TameStateFamily.widthSubsetReadout_fromOriginal_ancilla,
      ``ExtendibilityPaper.TameStateFamily.widthSubsetReadout_fromOriginal_ancilla_state] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
