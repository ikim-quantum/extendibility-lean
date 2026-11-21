import ExtendibilityPaper.SectionNine.BridgeFrameTrackedJoin
import ExtendibilityPaper.SectionNine.BridgeMarkedClearance

/-! A tracked material homotopy supplies literal marked annuli with
jointly continuous filled-disk maps to the fixed-scale deformation theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

def carryMarkedEnd {f g : ImmersedRegion d M N} (e : MarkedAnnularEnd f)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) (hm : ∀ x∈e.source, g.map x=A (f.map x)) : MarkedAnnularEnd g where
  annulus := e.annulus.postcompose A
  embedded := A.injective.comp e.embedded
  mark := e.mark
  physical z := (hm _ (mem_range_self z)).trans (congrArg A (e.physical z))
  outer := e.outer.postcompose A
  contained := by
    change range (A ∘ e.annulus.map)⊆_; rw [range_comp,SmoothDiskEmbedding.postcompose_image]
    exact image_mono e.contained
  outer_face := by
    change range (A ∘ e.outer.boundaryMap)=range (A ∘ fun n => e.annulus.map (n,1))
    rw [range_comp,range_comp,e.outer_face]

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ : ℝ}

/-- The fixed-scale tame path carries both original material markings and
keeps the prescribed separation of the *actual* filled balls. -/
theorem TrackedMaterialPath.fixed_scale {f : ImmersedRegion d M N}
    (e v : MarkedAnnularEnd f) (P : TrackedMaterialPath f e.source v.source e.outer.image v.outer.image δ)
    (p q : TameParameterSpace.Point b R) (h₀ : ∀ x, f.map x=p.f.map x)
    (h₁ : ∀ x, (P.region 1).map x=q.f.map x) (hδ : 0≤δ) :
    ∃ Γ : Path p q, ∀ t, ∃ E V : MarkedAnnularEnd (Γ t).f,
      E.mark=e.mark ∧ V.mark=v.mark ∧ ∀ x∈E.outer.image, ∀ y∈V.outer.image, δ≤dist x y := by
  let A (t : unitInterval) := carryMarkedEnd e (P.first t) (P.at_first t)
  let B (t : unitInterval) := carryMarkedEnd v (P.last t) (P.at_last t)
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P.region z.1.val).map z.2) := P.smooth.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  have ha : Continuous (fun z : unitInterval × RoundBall.Source d => (A z.1).outer.map z.2) :=
    P.first_smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (e.outer.map.contMDiff.continuous.comp continuous_snd))
  have hb : Continuous (fun z : unitInterval × RoundBall.Source d => (B z.1).outer.map z.2) :=
    P.last_smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (v.outer.map.contMDiff.continuous.comp continuous_snd))
  have hgap (t : unitInterval) : ∀ x∈(A t).outer.image, ∀ y∈(B t).outer.image, δ≤dist x y := by
    change ∀ x∈(e.outer.postcompose (P.first t)).image, ∀ y∈(v.outer.postcompose (P.last t)).image, _
    rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.postcompose_image]
    exact P.gap _ t.property
  obtain ⟨Γ,hΓ⟩ := BridgeSeparation.marked_regular_family p q (fun t => P.region t.val) hs
    (fun x => (P.start x).trans (h₀ x)) h₁ A B ha hb hδ
    (fun hp t => disjoint_left.mpr (fun z hz hz' => (not_le_of_gt hp) (by simpa using hgap t z hz z hz')))
    (hgap 0) (hgap 1)
  refine ⟨Γ,fun t => ?_⟩
  obtain ⟨s,k,hk,hm,E,V,hE,hV,_,_,hg⟩ := hΓ t
  exact ⟨E,V,hE,hV,hg⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
