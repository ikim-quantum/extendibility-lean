import ExtendibilityPaper.SectionNine.BridgeFrameTrackedPath
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Reverse a second tracked material path through a source
diffeomorphism. The original outer disk parametrizations follow actual
jointly smooth cap maps across the common endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
namespace TrackedMaterialPath
variable {f g : ImmersedRegion d M N} {U V : Set M} {F D F' D' : Set (Ambient d)} {δ : ℝ}
  (P : TrackedMaterialPath f U V F D δ) (Q : TrackedMaterialPath g U V F' D' δ)
  (hb : g.boundary=f.boundary) (hm : ∀ x, (P.region 1).map x=g.map x)
  (hF : P.first 1 '' F=F') (hD : P.last 1 '' D=D')

@[simp] theorem append_region_one : (P.append Q hb hm hF hD).region 1=Q.region 1 := by
  change joinedMaterialPath P.region Q.region 1=Q.region 1
  norm_num [joinedMaterialPath,lastJoinClock]

@[simp] theorem append_first_one (x : Ambient d) : (P.append Q hb hm hF hD).first 1 x=Q.first 1 (P.first 1 x) := by
  change Q.first (lastJoinClock 1) (P.first (firstJoinClock 1) x)=_
  norm_num [firstJoinClock,lastJoinClock,Real.smoothTransition.one_of_one_le]
@[simp] theorem append_last_one (x : Ambient d) : (P.append Q hb hm hF hD).last 1 x=Q.last 1 (P.last 1 x) := by
  change Q.last (lastJoinClock 1) (P.last (firstJoinClock 1) x)=_
  norm_num [firstJoinClock,lastJoinClock,Real.smoothTransition.one_of_one_le]

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']

private def pullbackRegion (b : SmoothBoundary d M N) (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (q : ImmersedRegion d M' N') : ImmersedRegion d M N where
  boundary := b
  map := ⟨q.map ∘ A,q.map.contMDiff.comp A.contMDiff⟩
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ d) (𝓡 d) (q.map ∘ A) x)
    rw [mfderiv_comp x (q.map.contMDiff.mdifferentiableAt (by simp)) (A.mdifferentiable (by simp) _)]
    exact (q.differential_injective _).comp ((A.mfderivToContinuousLinearEquiv (by simp) x).injective)

/-- Exact terminal map and sheet agreement connect all of both original
families on a single material domain, with smooth actual outer-cap
transports and the same quantitative clearance across the reversal. -/
theorem join_across_source {g' : ImmersedRegion d M' N'} {U' V' : Set M'}
    (S : TrackedMaterialPath g' U' V' F' D' δ)
    (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) (hm : ∀ x, (P.region 1).map x=(S.region 1).map (A x))
    (hu : MapsTo A U U') (hv : MapsTo A V V')
    (hF : P.first 1 '' F=S.first 1 '' F') (hD : P.last 1 '' D=S.last 1 '' D') :
    ∃ T : TrackedMaterialPath f U V F D δ, ∀ x, (T.region 1).map x=g'.map (A x) := by
  let q (t : ℝ) := pullbackRegion f.boundary A (S.region (1-t))
  let H (t : ℝ) := (S.first 1).symm.trans (S.first (1-t))
  let J (t : ℝ) := (S.last 1).symm.trans (S.last (1-t))
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) :=
    S.smooth.comp (((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst).prodMk (A.contMDiff.comp contMDiff_snd))
  have htrack (L : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (X : Set M') (X' : Set M)
      (hlt : ∀ t x, x∈X → (S.region t).map x=L t (g'.map x)) (hx : MapsTo A X' X)
      (t : ℝ) (x : M) (hh : x∈X') : (q t).map x=L (1-t) ((L 1).symm ((P.region 1).map x)) := by
    change (S.region (1-t)).map (A x)=_
    rw [hm,hlt _ _ (hx hh),hlt _ _ (hx hh),(L 1).symm_apply_apply]
  have hpre (L : Ambient d ≃ₘ[ℝ] Ambient d) (B : Set (Ambient d)) : L.symm '' (L '' B)=B := by
    rw [←image_comp,show (L.symm ∘ L : Ambient d → Ambient d)=id from funext L.symm_apply_apply,image_id]
  let R : TrackedMaterialPath (P.region 1) U V (S.first 1 '' F') (S.last 1 '' D') δ :=
    ⟨q,H,J,fun _ => (P.boundary 1).symm,hs,
      S.first_smooth.comp (((contDiff_const (c:=(1:ℝ))).sub contDiff_fst).prodMk ((S.first 1).symm.contDiff.comp contDiff_snd)),
      S.last_smooth.comp (((contDiff_const (c:=(1:ℝ))).sub contDiff_fst).prodMk ((S.last 1).symm.contDiff.comp contDiff_snd)),
      fun x => by simpa [q,pullbackRegion] using (hm x).symm,
      fun x => by simp [H],fun x => by simp [J],htrack _ U' U S.at_first hu,htrack _ V' V S.at_last hv,
      fun t ht => by
        change ∀ x∈(S.first (1-t) ∘ (S.first 1).symm) '' (S.first 1 '' F'),
          ∀ y∈(S.last (1-t) ∘ (S.last 1).symm) '' (S.last 1 '' D'), _
        rw [image_comp,image_comp,hpre,hpre]
        exact S.gap _ ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩
  refine ⟨P.append R (P.boundary 1) (fun _ => rfl) hF hD,?_⟩
  intro x
  rw [append_region_one]
  change (S.region (1-1)).map (A x)=_
  rw [sub_self,S.start]

end TrackedMaterialPath
end ExtendibilityPaper.SectionNine.BridgeFrame
