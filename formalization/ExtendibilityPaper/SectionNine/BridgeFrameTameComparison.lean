import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch
import ExtendibilityPaper.SectionNine.BridgeFrameJoin
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval

/-! Concatenate two actual bridge normalizations across common physical
sheet images, with the material source comparison and tameness derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡 (d-1)) ∞ N]

private def materialPullback (b : SmoothBoundary d M N) (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (g : ImmersedRegion d M' N') : ImmersedRegion d M N where
  boundary := b
  map := ⟨g.map ∘ A,g.map.contMDiff.comp A.contMDiff⟩
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ d) (𝓡 d) (g.map ∘ A) x)
    rw [mfderiv_comp x (g.map.contMDiff.mdifferentiableAt (by simp)) (A.mdifferentiable (by simp) _)]
    exact (g.differential_injective _).comp ((A.mfderivToContinuousLinearEquiv (by simp) x).injective)

/-- Equality of terminal marked sheet images and their incidences suffices
to join two smooth material motions into a single tame deformation. Every
slice is one of the actual input slices, with its original time and sheets. -/
theorem tame_join_at_sheets {ι : Type*} [Finite ι] (f : ImmersedRegion d M N) (g : ImmersedRegion d M' N')
    (p : ℝ → ImmersedRegion d M N) (q : ℝ → ImmersedRegion d M' N')
    (hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (p z.1).map z.2))
    (hq : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M' => (q z.1).map z.2))
    (hb : ∀ t, (p t).boundary=f.boundary) (hp₀ : ∀ x, (p 0).map x=f.map x)
    (hq₀ : ∀ x, (q 0).map x=g.map x)
    (C : ι → Set M) (D : ι → Set M') (hc : ∀ i, IsClosed (C i)) (hd : ∀ i, IsClosed (D i))
    (hcover : ∀ x, ∃ i, x∈C i) (hcover' : ∀ y, ∃ i, y∈D i)
    (hfi : ∀ i, InjOn (p 1).map (C i)) (hgi : ∀ i, InjOn (q 1).map (D i))
    (hinc : ∀ i j, (p 1).map '' (C i∩C j)=(q 1).map '' (D i∩D j))
    {n : f.UnitNormal} {R : ℝ} (collar : f.InnerNormalCollar n R) (hR : 0<R) :
    ∃ (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) (ε : ℝ) (_ : 0<ε)
      (h : I → TameParameterSpace.Point f.boundary ε),
      Continuous h ∧ (∀ i x, A x∈D i ↔ x∈C i) ∧
      (∀ x, (h 0).f.map x=f.map x) ∧ (∀ x, (h 1).f.map x=g.map (A x)) ∧
      ∀ t, ∃ s∈Icc (0:ℝ) 1, (∀ x, (h t).f.map x=(p s).map x) ∨
        (∀ x, (h t).f.map x=(q s).map (A x)) := by
  obtain ⟨A,hA,hm⟩ := diffeomorph_of_matching_sheets (p 1) (q 1) C D hc hd hcover hcover' hfi hgi hinc
  let Q (t : ℝ) := materialPullback f.boundary A (q (1-t))
  have hQ : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (Q z.1).map z.2) :=
    hq.comp (((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst).prodMk (A.contMDiff.comp contMDiff_snd))
  obtain ⟨H,hH,hH₀,hH₁,hstage⟩ := join_material_paths p Q hp hQ
    (fun x => by simpa [Q,materialPullback] using (hA x).symm)
  have hbound (t : ℝ) : f.boundary=(H t).boundary := by
    obtain ⟨s,_,h|h⟩ := hstage t
    · rw [h,hb]
    · rw [h]; rfl
  obtain ⟨ε,hε,h,hcont,hmap⟩ := collar.exists_uniform_tame_unitInterval hR H hbound hH
  refine ⟨A,ε,hε,h,hcont,hm,?_,?_,?_⟩
  · intro x
    rw [hmap]
    change (H 0).map x=_
    rw [hH₀,hp₀]
  · intro x
    rw [hmap]
    change (H 1).map x=_
    rw [hH₁]
    change (q (1-1)).map (A x)=_
    rw [sub_self,hq₀]
  · intro t
    obtain ⟨s,hs,h'|h'⟩ := hstage t
    · exact ⟨s,hs,Or.inl (fun x => by rw [hmap,h'])⟩
    · exact ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,Or.inr (fun x => by rw [hmap,h']; rfl)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
