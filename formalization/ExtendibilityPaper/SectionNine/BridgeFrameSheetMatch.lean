import ExtendibilityPaper.SectionNine.BridgeFrameMaterialChart
import ExtendibilityPaper.SectionNine.BridgeFrameSmoothSource

/-! Recover the material source identification from the physical images
of the terminal cap and tube sheets and their actual marked intersections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {X Y E ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [T2Space X] [T2Space Y] [T2Space E] [CompactSpace X] [CompactSpace Y] [Finite ι]

/-- Equal images of the pieces and their pairwise marked incidences give a
homeomorphism of material sources even when different sheets of the
immersion meet elsewhere in physical space. -/
theorem homeomorph_of_matching_sheets {f : X → E} {g : Y → E} (hf : Continuous f) (hg : Continuous g)
    (C : ι → Set X) (D : ι → Set Y) (hc : ∀ i, IsClosed (C i)) (hd : ∀ i, IsClosed (D i))
    (hcover : ∀ x, ∃ i, x∈C i) (hcover' : ∀ y, ∃ i, y∈D i)
    (hfi : ∀ i, InjOn f (C i)) (hgi : ∀ i, InjOn g (D i))
    (hinc : ∀ i j, f '' (C i∩C j)=g '' (D i∩D j)) :
    ∃ e : X ≃ₜ Y, (∀ x, g (e x)=f x) ∧ ∀ i x, e x∈D i ↔ x∈C i := by
  let R : Set (X × Y) := ⋃ i, (C i ×ˢ D i)∩{z | f z.1=g z.2}
  have hRc : IsClosed R := isClosed_iUnion_of_finite (fun i => ((hc i).prod (hd i)).inter
    (isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)))
  letI : CompactSpace R := isCompact_iff_compactSpace.mp hRc.isCompact
  have hrel (z : R) : ∃ i, z.val.1∈C i ∧ z.val.2∈D i ∧ f z.val.1=g z.val.2 := by
    obtain ⟨i,⟨hc,hd⟩,he⟩ := mem_iUnion.mp z.property
    exact ⟨i,hc,hd,he⟩
  have hxy (z : R) (i : ι) : z.val.2∈D i ↔ z.val.1∈C i := by
    obtain ⟨j,hx,hy,he⟩ := hrel z
    constructor
    · intro hi
      have hh := mem_image_of_mem g (show z.val.2∈D i∩D j from ⟨hi,hy⟩)
      rw [←hinc i j] at hh
      obtain ⟨v,hv,hve⟩ := hh
      exact (hfi j hv.2 hx (hve.trans he.symm)) ▸ hv.1
    · intro hi
      have hh := mem_image_of_mem f (show z.val.1∈C i∩C j from ⟨hi,hx⟩)
      rw [hinc i j] at hh
      obtain ⟨v,hv,hve⟩ := hh
      exact (hgi j hv.2 hy (hve.trans he)) ▸ hv.1
  have hsame (z : R) : f z.val.1=g z.val.2 := by obtain ⟨_,_,_,h⟩ := hrel z; exact h
  have him (i : ι) : f '' C i=g '' D i := by simpa using hinc i i
  let p (z : R) := z.val.1
  let q (z : R) := z.val.2
  have hpi : Bijective p := by
    constructor
    · intro z w he
      obtain ⟨i,hx⟩ := hcover (p z)
      have hw : p w∈C i := he ▸ hx
      exact Subtype.ext (Prod.ext he (hgi _ ((hxy z i).mpr hx) ((hxy w i).mpr hw)
        ((hsame z).symm.trans ((congrArg f he).trans (hsame w)))))
    · intro x
      obtain ⟨i,hx⟩ := hcover x
      have hh := mem_image_of_mem f hx
      rw [him] at hh
      obtain ⟨y,hy,he⟩ := hh
      exact ⟨⟨(x,y),mem_iUnion.mpr ⟨i,⟨hx,hy⟩,he.symm⟩⟩,rfl⟩
  have hqi : Bijective q := by
    constructor
    · intro z w he
      obtain ⟨i,hy⟩ := hcover' (q z)
      have hw : q w∈D i := he ▸ hy
      exact Subtype.ext (Prod.ext (hfi _ ((hxy z i).mp hy) ((hxy w i).mp hw)
        ((hsame z).trans ((congrArg g he).trans (hsame w).symm))) he)
    · intro y
      obtain ⟨i,hy⟩ := hcover' y
      have hh := mem_image_of_mem g hy
      rw [←him] at hh
      obtain ⟨x,hx,he⟩ := hh
      exact ⟨⟨(x,y),mem_iUnion.mpr ⟨i,⟨hx,hy⟩,he⟩⟩,rfl⟩
  let A := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective p hpi) (continuous_fst.comp continuous_subtype_val)
  let B := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective q hqi) (continuous_snd.comp continuous_subtype_val)
  refine ⟨A.symm.trans B,?_,?_⟩
  · intro x
    have h := (hsame (A.symm x)).symm
    change g (B (A.symm x))=f (A (A.symm x)) at h
    simpa using h
  · intro i x
    have h := hxy (A.symm x) i
    change B (A.symm x)∈D i ↔ A (A.symm x)∈C i at h
    simpa using h

section Smooth
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']

/-- Recover a source diffeomorphism from the terminal physical sheet
images and their marked incidences, without assuming any source
reparametrization or any smoothness of set-theoretic inverse maps. -/
theorem diffeomorph_of_matching_sheets (f : ImmersedRegion d M N) (g : ImmersedRegion d M' N')
    (C : ι → Set M) (D : ι → Set M') (hc : ∀ i, IsClosed (C i)) (hd : ∀ i, IsClosed (D i))
    (hcover : ∀ x, ∃ i, x∈C i) (hcover' : ∀ y, ∃ i, y∈D i)
    (hfi : ∀ i, InjOn f.map (C i)) (hgi : ∀ i, InjOn g.map (D i))
    (hinc : ∀ i j, f.map '' (C i∩C j)=g.map '' (D i∩D j)) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, g.map (A x)=f.map x) ∧
      ∀ i x, A x∈D i ↔ x∈C i := by
  obtain ⟨e,he,hm⟩ := homeomorph_of_matching_sheets f.map.contMDiff.continuous g.map.contMDiff.continuous
    C D hc hd hcover hcover' hfi hgi hinc
  obtain ⟨A,hA⟩ := material_diffeomorph_of_homeomorph f g e he
  exact ⟨A,fun x => (congrArg g.map (hA x)).trans (he x),fun i x => hA x ▸ hm i x⟩
end Smooth

end ExtendibilityPaper.SectionNine.BridgeFrame
