import ExtendibilityPaper.SectionNine.BridgeSeparation
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialRoundify
import ExtendibilityPaper.SectionSeven.RegularHomotopy
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! Clearance amplification on the two marked material annuli of an
immersed bridge. The input is a jointly smooth regular family with its
original smooth filled ends. -/
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSeparation
open _root_.ExtendibilityPaper.Geometry Geometry.TameParameterSpace BridgeFrame
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R δ : ℝ}

/-- Move a marked annulus and its outer filling by the same ambient
diffeomorphism as the entire bridge. Its material marking is preserved. -/
def moveEnd {f g : ImmersedRegion d M N} (e : MarkedAnnularEnd f)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) (h : ∀ x, g.map x = A (f.map x)) :
    MarkedAnnularEnd g where
  annulus := e.annulus.postcompose A
  embedded := A.injective.comp e.embedded
  mark := e.mark
  physical z := (h _).trans (congrArg A (e.physical z))
  outer := e.outer.postcompose A
  contained := by
    change range (A ∘ e.annulus.map) ⊆ _
    rw [range_comp, SmoothDiskEmbedding.postcompose_image]
    exact image_mono e.contained
  outer_face := by
    change range (A ∘ e.outer.boundaryMap) = range (A ∘ (fun n => e.annulus.map (n,1)))
    rw [range_comp, range_comp, e.outer_face]

variable [CompactSpace M] [T2Space M]
/-- The quantitative and fixed-tame-scale clauses of bridge deformation
follow from a raw regular family of bridges with the original marked ends.
For a positive requested gap the middle must only keep the fillings
disjoint. For zero requested gap their physical images can coincide. -/
theorem marked_regular_family (p q : Point b R)
    (f : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun x : unitInterval × M => (f x.1).map x.2))
    (h₀ : ∀ x, (f 0).map x = p.f.map x) (h₁ : ∀ x, (f 1).map x = q.f.map x)
    (a v : ∀ t, MarkedAnnularEnd (f t))
    (ha : Continuous (fun u : unitInterval × RoundBall.Source d => (a u.1).outer.map u.2))
    (hv : Continuous (fun u : unitInterval × RoundBall.Source d => (v u.1).outer.map u.2))
    (hδ : 0 ≤ δ) (hsep : 0 < δ → ∀ t, Disjoint (a t).outer.image (v t).outer.image)
    (start : ∀ x∈(a 0).outer.image, ∀ y∈(v 0).outer.image, δ ≤ dist x y)
    (finish : ∀ x∈(a 1).outer.image, ∀ y∈(v 1).outer.image, δ ≤ dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1 ≤ k ∧
      (∀ x, (Γ t).f.map x = k • (f s).map x) ∧
      ∃ A B : MarkedAnnularEnd (Γ t).f, A.mark = (a s).mark ∧ B.mark = (v s).mark ∧
        (∀ x, A.outer.map x = k • (a s).outer.map x) ∧
        (∀ x, B.outer.map x = k • (v s).outer.map x) ∧
        ∀ x∈A.outer.image, ∀ y∈B.outer.image, δ ≤ dist x y := by
  obtain ⟨ε,hε,hεR,γ,hγ⟩ := SectionSeven.RegularHomotopy.path_lift p q f hs h₀ h₁
  let l := ContinuousMap.curry (⟨_,ha⟩ : C(unitInterval × RoundBall.Source d, Ambient d))
  let r := ContinuousMap.curry (⟨_,hv⟩ : C(unitInterval × RoundBall.Source d, Ambient d))
  let L : Placed b R (RoundBall.Source d) := (p,l 0,r 0)
  let D : Placed b R (RoundBall.Source d) := (q,l 1,r 1)
  let pair : Path (L.1.restrictScale hε hεR, L.2) (D.1.restrictScale hε hεR, D.2) :=
    { toFun := fun t => (γ t, l t, r t)
      continuous_toFun := γ.continuous.prodMk (l.continuous.prodMk r.continuous)
      source' := Prod.ext γ.source rfl
      target' := Prod.ext γ.target rfl }
  obtain ⟨Γ, hc, htrack⟩ := preserve_clearance L D hε hεR pair
    (fun h t x y he => Set.disjoint_left.mp (hsep h t) (mem_range_self x)
      (he.symm ▸ mem_range_self y)) hδ
    (fun x y => start _ (mem_range_self x) _ (mem_range_self y))
    (fun x y => finish _ (mem_range_self x) _ (mem_range_self y))
  refine ⟨Γ.map continuous_fst, fun t => ?_⟩
  obtain ⟨s,k,hk,h⟩ := htrack t
  have hm (x : M) : (Γ t).1.f.map x = k • (f s).map x :=
    (h.1 x).trans (congrArg (fun u => k • u) (hγ s x))
  let Φ := ambientSimilarity (0 : Ambient d) k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)
  have hΦ (x : Ambient d) : Φ x = k • x := by change 0 + k • x = _; exact zero_add _
  have hf (x : M) : (Γ t).1.f.map x = Φ ((f s).map x) := (hm x).trans (hΦ _).symm
  refine ⟨s,k,hk,hm,moveEnd (a s) Φ hf,moveEnd (v s) Φ hf,rfl,rfl,
    fun x => hΦ _, fun x => hΦ _, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  have H := hc t x y
  rw [h.2.1 x, h.2.2 y] at H
  change δ ≤ dist (Φ ((a s).outer.map x)) (Φ ((v s).outer.map y))
  rw [hΦ, hΦ]
  exact H

end ExtendibilityPaper.SectionNine.BridgeSeparation
