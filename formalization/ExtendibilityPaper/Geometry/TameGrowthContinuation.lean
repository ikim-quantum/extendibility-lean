import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

/-!
# Compact endpoint continuation through a locally injective map

A continuous curve in a compact Hausdorff space cannot switch indefinitely
between local inverse branches while its image approaches one endpoint.
A cluster point has the required endpoint image. Compact frontier images
then trap a connected terminal segment in every neighborhood of that point.
The resulting limit is proved from compactness and local injectivity; no
endpoint or pre-existing continuation is assumed.
-/

noncomputable section

open Set Filter Topology

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A connected set that meets an open set and avoids its frontier is trapped
inside that open set. -/
theorem preconnected_subset_of_avoids_frontier {S U : Set X}
    (hS : IsPreconnected S) (hU : IsOpen U) (hmeet : (S ∩ U).Nonempty)
    (havoid : Disjoint S (frontier U)) : S ⊆ U := by
  apply hS.subset_of_closure_inter_subset hU hmeet
  rintro x ⟨hxclosure,hxS⟩
  by_contra hxU
  have hxf : x ∈ frontier U := by
    rw [hU.frontier_eq]
    exact ⟨hxclosure,hxU⟩
  exact Set.disjoint_left.mp havoid hxS hxf

/-- A cluster point of a continuous branch whose image converges must map
to that image limit. -/
theorem image_eq_of_branch_cluster [T2Space Y] {f : X → Y} (hf : Continuous f)
    {γ : ℝ → X} {T : ℝ} {y₀ : Y}
    (himage : Tendsto (f ∘ γ) (𝓝[<] T) (𝓝 y₀))
    {x : X} (hx : MapClusterPt x (𝓝[<] T) γ) : f x = y₀ := by
  have hfx : MapClusterPt (f x) (𝓝[<] T) (f ∘ γ) := hx.continuousAt_comp hf.continuousAt
  exact eq_of_nhds_neBot (hfx.clusterPt.mono himage)

/-- A curve continuous before an endpoint, with a convergent image through a
continuous locally injective map, has a limit whenever its source is compact
Hausdorff. Local injectivity is used only to exclude the endpoint image from
small neighborhood frontiers. -/
theorem exists_endpoint_of_compact_locallyInjective_Ioo
    [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : IsLocallyInjective f)
    {γ : ℝ → X} {t₀ T : ℝ} {y₀ : Y} (ht₀ : t₀ < T)
    (hγ : ContinuousOn γ (Ioo t₀ T))
    (himage : Tendsto (f ∘ γ) (𝓝[<] T) (𝓝 y₀)) :
    ∃ x : X, Tendsto γ (𝓝[<] T) (𝓝 x) ∧ f x = y₀ := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (Filter.map γ (𝓝[<] T))
  have hxmap : MapClusterPt x (𝓝[<] T) γ := hx
  have hfx : f x = y₀ := image_eq_of_branch_cluster hf himage hxmap
  refine ⟨x,?_,hfx⟩
  obtain ⟨W,hW,hxW,hWinj⟩ := hinj x
  apply Filter.tendsto_def.mpr
  intro V hV
  obtain ⟨U,⟨hxU,hU⟩,hUsub⟩ :=
    (hasBasis_opens_closure x).mem_iff.mp (inter_mem hV (hW.mem_nhds hxW))
  have hnotimage : y₀ ∉ f '' frontier U := by
    rintro ⟨z,hzf,hzy⟩
    have hzW : z ∈ W := (hUsub (frontier_subset_closure hzf)).2
    have hzx : z = x := hWinj hzW hxW (hzy.trans hfx.symm)
    have hznot : z ∉ U := by
      rw [hU.frontier_eq] at hzf
      exact hzf.2
    exact hznot (hzx ▸ hxU)
  have hclosed : IsClosed (f '' frontier U) :=
    (isClosed_frontier.isCompact.image hf).isClosed
  have hevent : ∀ᶠ t in 𝓝[<] T, γ t ∉ frontier U := by
    have hev := himage (hclosed.isOpen_compl.mem_nhds hnotimage)
    filter_upwards [hev] with t ht
    intro htf
    exact ht ⟨γ t,htf,rfl⟩
  obtain ⟨a,ha,haavoid⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht₀).mp hevent
  have hconn : IsPreconnected (γ '' Ioo a T) :=
    isPreconnected_Ioo.image γ (hγ.mono (Ioo_subset_Ioo ha.1 le_rfl))
  have hmeet : (γ '' Ioo a T ∩ U).Nonempty := by
    have hfreq : ∃ᶠ t in 𝓝[<] T, γ t ∈ U := hxmap.frequently (hU.mem_nhds hxU)
    obtain ⟨t,htu,ht⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT ha.2)).exists
    exact ⟨γ t,⟨t,ht,rfl⟩,htu⟩
  have havoid : Disjoint (γ '' Ioo a T) (frontier U) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ hzf
    exact haavoid ht hzf
  have htrap : γ '' Ioo a T ⊆ U :=
    preconnected_subset_of_avoids_frontier hconn hU hmeet havoid
  apply mem_of_superset (Ioo_mem_nhdsLT ha.2)
  intro t ht
  exact (hUsub (subset_closure (htrap ⟨t,ht,rfl⟩))).1

/-- The same continuation result for a curve defined on the full left half-line. -/
theorem exists_endpoint_of_compact_locallyInjective
    [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : IsLocallyInjective f)
    {γ : ℝ → X} {T : ℝ} {y₀ : Y}
    (hγ : ContinuousOn γ (Iio T))
    (himage : Tendsto (f ∘ γ) (𝓝[<] T) (𝓝 y₀)) :
    ∃ x : X, Tendsto γ (𝓝[<] T) (𝓝 x) ∧ f x = y₀ :=
  exists_endpoint_of_compact_locallyInjective_Ioo hf hinj
    (by linarith : T - 1 < T) (hγ.mono Ioo_subset_Iio_self) himage

/-- The endpoint is unique as a limit of the given branch, even when the
endpoint image has several distinct preimages. -/
theorem existsUnique_endpoint_of_compact_locallyInjective_Ioo
    [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : IsLocallyInjective f)
    {γ : ℝ → X} {t₀ T : ℝ} {y₀ : Y} (ht₀ : t₀ < T)
    (hγ : ContinuousOn γ (Ioo t₀ T))
    (himage : Tendsto (f ∘ γ) (𝓝[<] T) (𝓝 y₀)) :
    ∃! x : X, Tendsto γ (𝓝[<] T) (𝓝 x) ∧ f x = y₀ := by
  obtain ⟨x,hx,hfx⟩ := exists_endpoint_of_compact_locallyInjective_Ioo hf hinj ht₀ hγ himage
  exact ⟨x,⟨hx,hfx⟩,fun y hy ↦ tendsto_nhds_unique hy.1 hx⟩

/-- Updating just the endpoint turns the branch into a continuous curve on
its half-closed interval, and its image has the prescribed endpoint value. -/
theorem exists_continuous_endpoint_extension
    [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : IsLocallyInjective f)
    {γ : ℝ → X} {t₀ T : ℝ} {y₀ : Y} (ht₀ : t₀ < T)
    (hγ : ContinuousOn γ (Ioo t₀ T))
    (himage : Tendsto (f ∘ γ) (𝓝[<] T) (𝓝 y₀)) :
    ∃ x : X, ContinuousOn (Function.update γ T x) (Ioc t₀ T) ∧
      (∀ t < T, Function.update γ T x t = γ t) ∧ f x = y₀ := by
  classical
  obtain ⟨x,hx,hfx⟩ := exists_endpoint_of_compact_locallyInjective_Ioo hf hinj ht₀ hγ himage
  refine ⟨x,?_,?_,hfx⟩
  · rw [continuousOn_update_iff, Ioc_sdiff_right]
    exact ⟨hγ,fun _ ↦ hx.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)⟩
  · intro t ht
    exact Function.update_of_ne (ne_of_lt ht) _ _

end ExtendibilityPaper.Geometry
