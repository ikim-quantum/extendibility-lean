import ExtendibilityPaper.SectionNine.BridgeFrameMaterialPlacement
import ExtendibilityPaper.SectionNine.BridgeFramePortPair
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Common round physical profiles and preservation of a raw tube's entire
core differential when its ambient cap placement is applied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'}

theorem common_round_material_profiles (hd : 2≤d) (a b : MarkedAnnularEnd f) (a' b' : MarkedAnnularEnd f')
    (n m n' m' : RoundBall.Boundary d) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈a'.outer.image, ∀ y∈b'.outer.image, δ≤dist x y) :
    ∃ u v : RoundMarkedEnd d,
      Nonempty (AmbientPairPlacement (a.profile n) (b.profile m) u.profile v.profile δ) ∧
      Nonempty (AmbientPairPlacement (a'.profile n') (b'.profile m') u.profile v.profile δ) ∧
      ∀ x∈u.filled, ∀ y∈v.filled, δ≤dist x y := by
  obtain ⟨u,v,⟨P⟩⟩ := roundify_separated_pair a b n m hδ hsep
  obtain ⟨u',v',⟨Q⟩⟩ := roundify_separated_pair a' b' n' m' hδ hsep'
  have hp (u v : RoundMarkedEnd d) {a b : MaterialEndProfile d} (A : AmbientPairPlacement a b u.profile v.profile δ) :
      ∀ x∈u.filled, ∀ y∈v.filled, δ≤dist x y := by
    change ∀ x∈u.profile.filling, ∀ y∈v.profile.filling, _
    rw [←A.first.filling,←A.last.filling]
    exact A.clearance 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨J⟩ := round_pair_placement hd u v u' v' hδ (hp _ _ P) (hp _ _ Q)
  exact ⟨u',v',⟨P.trans J⟩,⟨Q⟩,hp _ _ Q⟩

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regular_frame_postcompose (H : E ≃ₘ[ℝ] E) {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (hi : (materialFrame g s).IsInvertible) : (materialFrame (H ∘ g) s).IsInvertible := by
  obtain ⟨A,hA⟩ := hi
  let B : E ≃L[ℝ] E := H.mfderivToContinuousLinearEquiv (by simp) (g (s,0))
  have hb : B.toContinuousLinearMap=fderiv ℝ H (g (s,0)) := by
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) H (g (s,0))=_
    rw [mfderiv_eq_fderiv]; rfl
  refine ⟨A.trans B,?_⟩
  change _=fderiv ℝ (H ∘ g) (s,0)
  rw [fderiv_comp _ (H.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) _),←hb]
  change _=B.toContinuousLinearMap.comp (materialFrame g s)
  rw [←hA]; rfl

end ExtendibilityPaper.SectionNine.BridgeFrame
