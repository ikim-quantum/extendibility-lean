import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverSupport

noncomputable section
open Set Filter Topology
namespace ExtendibilityPaper.Geometry

/-- Physical surjectivity near a source point implies coverage in its actual
source sheet. Local physical injectivity identifies the lifted preimage. -/
theorem exists_eventual_local_range_cover
    {P X Y E : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E]
    (F : Y → E) (hF : Continuous F) (hFi : IsLocallyInjective F)
    (f : P → X → E) (L : P → X → Y)
    (hL : Continuous (fun qx : P × X => L qx.1 qx.2))
    (hphysical : ∀ q x, F (L q x) = f q x)
    (p : P) (x : X)
    (hsurj : ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 (f p x), ∀ᶠ q in 𝓝 p, SurjOn (f q) U W) :
    ∃ O ∈ 𝓝 (L p x), ∀ᶠ q in 𝓝 p, O ⊆ range (L q) := by
  obtain ⟨W,hWo,hxW,hWi⟩ := hFi (L p x)
  have hpre : (fun qx : P × X => L qx.1 qx.2) ⁻¹' W ∈ 𝓝 (p,x) :=
    hL.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
  rw [nhds_prod_eq] at hpre
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨V,hV,hVs⟩ := hsurj B hB
  have hVF : V ∈ 𝓝 (F (L p x)) := by rwa [hphysical]
  refine ⟨W ∩ F ⁻¹' V,inter_mem (hWo.mem_nhds hxW) (hF.continuousAt.preimage_mem_nhds hVF),?_⟩
  filter_upwards [hA,hVs] with q hq hqs
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hqs hy.2
  refine ⟨z,hWi (hAB (show (q,z) ∈ A ×ˢ B from ⟨hq,hz⟩)) hy.1 ?_⟩
  exact (hphysical q z).trans hzy

/-- Compactness turns coverage of a neighborhood of each included point
into one parameter neighborhood covering the entire smaller source. -/
theorem eventually_range_cover_of_compact
    {P X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace Z]
    (L : P → X → Y) (i : Z → Y) (hi : Continuous i) (p : P)
    (hlocal : ∀ z, ∃ O ∈ 𝓝 (i z), ∀ᶠ q in 𝓝 p, O ⊆ range (L q)) :
    ∀ᶠ q in 𝓝 p, range i ⊆ range (L q) := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ z ∈ (univ : Set Z), i z ∈ range (L q) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    obtain ⟨O,hO,hcover⟩ := hlocal z
    have hq : ∀ᶠ qz : P × Z in 𝓝 (p,z), O ⊆ range (L qz.1) :=
      continuous_fst.continuousAt (x := (p,z)) hcover
    have hz : ∀ᶠ qz : P × Z in 𝓝 (p,z), i qz.2 ∈ O :=
      (hi.comp continuous_snd).continuousAt hO
    filter_upwards [hq,hz] with qz hqz hqz'
    exact hqz hqz'
  filter_upwards [hh] with q hq
  rintro y ⟨z,rfl⟩
  exact hq z (mem_univ _)

end ExtendibilityPaper.Geometry
