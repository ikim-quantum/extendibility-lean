import ExtendibilityPaper.SectionNine.BridgeFrameTrackedJoin

/-! Compatible terminal normalizations on two possibly different
material sources, together with their composition with actual starting
motions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']

structure MatchedPathPair (f : ImmersedRegion d M N) (g : ImmersedRegion d M' N') (U V : Set M)
    (U' V' : Set M') (F D F' D' : Set (Ambient d)) (δ : ℝ) where
  left : TrackedMaterialPath f U V F D δ
  right : TrackedMaterialPath g U' V' F' D' δ
  alignment : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞
  endpoint : ∀ x, (left.region 1).map x=(right.region 1).map (alignment x)
  near_mark : ∀ x, alignment x∈U' ↔ x∈U
  far_mark : ∀ x, alignment x∈V' ↔ x∈V
  near_fill : left.first 1 '' F=right.first 1 '' F'
  far_fill : left.last 1 '' D=right.last 1 '' D'

namespace MatchedPathPair
variable {f f₀ : ImmersedRegion d M N} {g g₀ : ImmersedRegion d M' N'} {U V : Set M} {U' V' : Set M'}
  {F D F' D' B C B' C' : Set (Ambient d)} {δ : ℝ}

def prepend (M : MatchedPathPair f g U V U' V' F D F' D' δ) (P : TrackedMaterialPath f₀ U V B C δ)
    (Q : TrackedMaterialPath g₀ U' V' B' C' δ) (hb : f.boundary=f₀.boundary) (hb' : g.boundary=g₀.boundary)
    (hl : ∀ x, (P.region 1).map x=f.map x) (hr : ∀ x, (Q.region 1).map x=g.map x)
    (hF : P.first 1 '' B=F) (hD : P.last 1 '' C=D) (hF' : Q.first 1 '' B'=F') (hD' : Q.last 1 '' C'=D') :
    MatchedPathPair f₀ g₀ U V U' V' B C B' C' δ := by
  let p := P.append M.left hb hl hF hD
  let q := Q.append M.right hb' hr hF' hD'
  refine ⟨p,q,M.alignment,fun x => by simpa [p,q] using M.endpoint x,M.near_mark,M.far_mark,?_,?_⟩
  · rw [show (p.first 1 : Ambient d → Ambient d)=(M.left.first 1 ∘ P.first 1) from funext (fun x => P.append_first_one M.left hb hl hF hD x),
      show (q.first 1 : Ambient d → Ambient d)=(M.right.first 1 ∘ Q.first 1) from funext (fun x => Q.append_first_one M.right hb' hr hF' hD' x),
      image_comp,image_comp,hF,hF',M.near_fill]
  · rw [show (p.last 1 : Ambient d → Ambient d)=(M.left.last 1 ∘ P.last 1) from funext (fun x => P.append_last_one M.left hb hl hF hD x),
      show (q.last 1 : Ambient d → Ambient d)=(M.right.last 1 ∘ Q.last 1) from funext (fun x => Q.append_last_one M.right hb' hr hF' hD' x),
      image_comp,image_comp,hD,hD',M.far_fill]

theorem connect [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] (M : MatchedPathPair f g U V U' V' F D F' D' δ) :
    ∃ T : TrackedMaterialPath f U V F D δ, ∀ x, (T.region 1).map x=g.map (M.alignment x) :=
  M.left.join_across_source M.right M.alignment M.endpoint (fun x hx => (M.near_mark x).2 hx)
    (fun x hx => (M.far_mark x).2 hx) M.near_fill M.far_fill

end MatchedPathPair
end ExtendibilityPaper.SectionNine.BridgeFrame
