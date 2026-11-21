import ExtendibilityPaper.Geometry.WorkingCollarLift
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set Filter Topology

namespace ExtendibilityPaper.Geometry

/-- Local injectivity becomes injectivity on a neighborhood of any compact
subset on which the map is already injective. -/
theorem exists_injOn_open_neighborhood_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {F : X → Y} (hF : Continuous F) (hloc : IsLocallyInjective F)
    {K : Set X} (hK : IsCompact K) (hKi : InjOn F K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn F U := by
  choose V hVo hxV hVi using hloc
  let W : Set (X × X) := {p | F p.1 ≠ F p.2} ∪ ⋃ x, V x ×ˢ V x
  have hW : IsOpen W :=
    (isClosed_eq (hF.comp continuous_fst) (hF.comp continuous_snd)).isOpen_compl.union
      (isOpen_iUnion fun x => (hVo x).prod (hVo x))
  have hKW : K ×ˢ K ⊆ W := by
    intro p hp
    by_cases h : F p.1 = F p.2
    · have he : p.1 = p.2 := hKi hp.1 hp.2 h
      right
      exact mem_iUnion.mpr ⟨p.1, hxV p.1, he ▸ hxV p.1⟩
    · exact Or.inl h
  obtain ⟨U, V', hU, hV', hKU, hKV, hUV⟩ := generalized_tube_lemma hK hK hW hKW
  refine ⟨U ∩ V', hU.inter hV', subset_inter hKU hKV, ?_⟩
  intro x hx y hy he
  rcases hUV (show (x, y) ∈ U ×ˢ V' from ⟨hx.1, hy.2⟩) with h | h
  · exact False.elim (h he)
  · obtain ⟨z, hz⟩ := mem_iUnion.mp h
    exact hVi z hz.1 hz.2 he

/-- An actual local homeomorphism, injective on a compact set, has a single
open inverse neighborhood of that compact set. A prescribed open margin may
be retained throughout. -/
theorem exists_openPartialHomeomorph_near_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]
    {F : X → Y} (hF : Continuous F) (hloc : IsLocallyInjective F)
    {K : Set X} (hK : IsCompact K) (hKi : InjOn F K)
    (hchart : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ (F : X → Y) = e)
    {S : Set X} (hS : IsOpen S) (hKS : K ⊆ S) :
    ∃ e : OpenPartialHomeomorph X Y,
      K ⊆ e.source ∧ (F : X → Y) = e ∧ e.source ⊆ S := by
  choose e hxe he using hchart
  let O := ⋃ (x : X) (hx : x ∈ K), (e x hx).source
  have hO : IsOpen O := isOpen_iUnion fun x => isOpen_iUnion fun hx => (e x hx).open_source
  have hKO : K ⊆ O := fun x hx => mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hxe x hx⟩⟩
  have hlO : IsLocalHomeomorphOn F O := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨hyK, hxy⟩ := mem_iUnion.mp hy
    exact ⟨e y hyK, hxy, he y hyK⟩
  obtain ⟨V, hV, hKV, hiV⟩ := exists_injOn_open_neighborhood_of_compact hF hloc hK hKi
  let U := V ∩ O ∩ S
  have hU : IsOpen U := (hV.inter hO).inter hS
  have hi : InjOn F U := hiV.mono (fun _ h => h.1.1)
  have ho : IsOpenMap (U.domRestrict F) := by
    apply IsOpenMap.of_nhds_le
    intro x
    have hh := hlO.map_nhds_eq x.property.1.2
    have hv := hU.isOpenEmbedding_subtypeVal.map_nhds_eq x
    change 𝓝 (F x.val) ≤ Filter.map (F ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, hv, hh]
  let q := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv F U) hF.continuousOn ho hU
  exact ⟨q, fun x hx => ⟨⟨hKV hx, hKO hx⟩, hKS hx⟩, rfl, fun _ h => h.2⟩

end ExtendibilityPaper.Geometry
