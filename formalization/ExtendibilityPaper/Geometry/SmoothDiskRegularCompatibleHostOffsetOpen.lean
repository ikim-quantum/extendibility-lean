import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetInjective
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryCharts

/-!
# Openness of the actual compatible-host inward displacement

The local models are the already constructed canonical piece collars,
conjugated by actual boundary and source charts.  This proves openness on
the original labeled host, including the shared seam.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

/-- A concrete collar conjugacy gives equality of neighborhood filters.
The domain is an actual open strip, and agreement is required only where
the two actual source charts apply. -/
theorem map_nhds_eq_of_collar_models
    {N T H B S : Type*} [TopologicalSpace N] [TopologicalSpace T]
    [TopologicalSpace H] [TopologicalSpace B] [TopologicalSpace S]
    {D : Set (N × T)} (hD : IsOpen D) (Ψ : D → H) (hΨ : Continuous Ψ)
    (e : OpenPartialHomeomorph N B) (c : OpenPartialHomeomorph (B × T) S)
    (h : OpenPartialHomeomorph H S) (z : D)
    (he : z.val.1 ∈ e.source) (hh : Ψ z ∈ h.source)
    (hmodel : ∀ w : D, w.val.1 ∈ e.source → Ψ w ∈ h.source →
      (e w.val.1,w.val.2) ∈ c.source ∧ h (Ψ w)=c (e w.val.1,w.val.2)) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  let k := ((e.prod (OpenPartialHomeomorph.refl T)).trans c).trans h.symm
  have hc := hmodel z he hh
  have hk : z.val ∈ k.source := by
    change (z.val ∈ e.source ×ˢ univ ∧ (e z.val.1,z.val.2) ∈ c.source) ∧
      c (e z.val.1,z.val.2) ∈ h.target
    exact ⟨⟨⟨he,mem_univ _⟩,hc.1⟩,hc.2 ▸ h.map_source hh⟩
  have hevent : Ψ =ᶠ[𝓝 z] (fun w : D => k w.val) := by
    have h₁ : ∀ᶠ w : D in 𝓝 z, w.val.1 ∈ e.source :=
      (e.open_source.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds he
    have h₂ : ∀ᶠ w : D in 𝓝 z, Ψ w ∈ h.source :=
      (h.open_source.preimage hΨ).mem_nhds hh
    filter_upwards [h₁,h₂] with w hw₁ hw₂
    change Ψ w=h.symm (c (e w.val.1,w.val.2))
    rw [← (hmodel w hw₁ hw₂).2,h.left_inv hw₂]
  calc
    Filter.map Ψ (𝓝 z)=Filter.map (fun w : D => k w.val) (𝓝 z) := Filter.map_congr hevent
    _=Filter.map k (Filter.map (Subtype.val : D → N × T) (𝓝 z)) := (Filter.map_map).symm
    _=Filter.map k (𝓝 z.val) := by rw [hD.isOpenEmbedding_subtypeVal.map_nhds_eq]
    _=𝓝 (k z.val) := k.map_nhds_eq hk
    _=𝓝 (Ψ z) := congrArg nhds hevent.self_of_nhds.symm

end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "ν" => F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
local notation "G" => F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha

theorem regularCompatibleHostOffsetBase_positive_of_target_positive (z : D)
    (hz : 0<(Ψ z).val.2) : 0<z.val.1.val.val.2 := by
  by_contra h
  have hh := F.regularCompatibleHostInwardOffset_height_nonpos i htame hΓ ha haR hL hcover hmargin hb z (le_of_not_gt h)
  exact (not_lt_of_ge hh) hz

theorem regularCompatibleHostOffsetBase_negative_of_target_negative (z : D)
    (hz : (Ψ z).val.2<0) : z.val.1.val.val.2<0 := by
  by_contra h
  have hh := F.regularCompatibleHostInwardOffset_height_nonneg i htame hΓ ha haR hL hcover hmargin hb z (le_of_not_gt h)
  exact (not_lt_of_ge hh) hz

theorem regularCompatibleHostOffset_exterior_of_target_zero (z : D)
    (hz : (Ψ z).val.2=0) : P z.val.1.val∉F.image ∧ P (Ψ z)∉F.image := by
  have hs : P (Ψ z)∈G := DoubledCompactSource.physical_mem_shared_of_height_zero
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) (Ψ z) hz
  exact ⟨F.regularCompatibleHostOffsetBase_exterior_of_shared_target i htame hΓ ha haR hL hcover hmargin hb z hs,
    F.regularCompatibleSharedRegion_subset_exterior i ha hs⟩

include htame hΓ haR hL hcover hmargin hb in
private theorem offsetOpen_map_nhds_eq_of_piece
    (g : Ambient d → ℝ) (e : OpenPartialHomeomorph N {x | g x=0})
    (c : OpenPartialHomeomorph ({x | g x=0} × EuclideanHalfSpace 1) {x | g x≤0})
    (h : OpenPartialHomeomorph H {x | g x≤0})
    (hephys : ∀ x∈e.source, (e x).val=P x.val)
    (hnormal : ∀ x∈e.source, ν x=SmoothLevel.normal g (P x.val))
    (hcsource : ∀ x t, t.val 0<regularCompatibleTameRadius d a → (x,t)∈c.source)
    (hcphys : ∀ p∈c.source, (c p).val=p.1.val-p.2.val 0 • SmoothLevel.normal g p.1.val)
    (hhphys : ∀ x∈h.source, (h x).val=P x)
    (z : D) (he : z.val.1∈e.source) (hh : Ψ z∈h.source) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  apply map_nhds_eq_of_collar_models
    (F.isOpen_regularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb)
    Ψ (F.continuous_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb)
    e c h z he hh
  intro w hwe hwh
  have hc := hcsource (e w.val.1) w.val.2 w.property
  refine ⟨hc,Subtype.ext ?_⟩
  rw [hhphys _ hwh,F.regularCompatibleHostInwardOffset_physical i htame hΓ ha haR hL hcover hmargin hb,
    hcphys _ hc,hephys _ hwe,hnormal _ hwe]

include hcover in
private theorem offsetOpen_bufferedCover :
    thickening (2*a) F.image⊆ball F.outerBallCenter ((L+b)-(depth+b)) := by
  convert hcover using 1
  congr 1
  ring

include ha hcover hmargin hb in
private theorem offsetOpen_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

private theorem offsetOpen_map_nhds_positive (z : D) (hz : 0<(Ψ z).val.2) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  have hbase := F.regularCompatibleHostOffsetBase_positive_of_target_positive i htame hΓ ha haR hL hcover hmargin hb z hz
  let e := F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  let h := F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  let := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleUpperHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.offsetOpen_map_nhds_eq_of_piece i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleLeftDefiningFunction i a ha (L+b)) e cp.collar.chart h
  · exact F.regularCompatibleHostPositiveBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_left i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · exact F.regularCompatiblePositiveSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.offsetOpen_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  · exact hbase
  · exact hz

private theorem offsetOpen_map_nhds_negative (z : D) (hz : (Ψ z).val.2<0) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  have hbase := F.regularCompatibleHostOffsetBase_negative_of_target_negative i htame hΓ ha haR hL hcover hmargin hb z hz
  let e := F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  let h := F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  let := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleLowerHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.offsetOpen_map_nhds_eq_of_piece i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleRightDefiningFunction i a ha (L+b)) e cp.collar.chart h
  · exact F.regularCompatibleHostNegativeBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_right i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · exact F.regularCompatibleNegativeSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.offsetOpen_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  · exact hbase
  · exact hz

private theorem offsetOpen_map_nhds_exterior (z : D)
    (hbase : P z.val.1.val∉F.image) (hz : P (Ψ z)∉F.image) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  let e := F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  let h := F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_outerCover ha hcover hmargin hb)
  let := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleCommonHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.offsetOpen_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.offsetOpen_map_nhds_eq_of_piece i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleCommonDefiningFunction i a ha (L+b)) e cp.collar.chart h
  · exact F.regularCompatibleHostExteriorBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.val.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · intro x _
    exact F.regularCompatibleExteriorSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.offsetOpen_outerCover ha hcover hmargin hb) x
  · exact hbase
  · exact hz

/-- The true inward displacement preserves neighborhood filters at every
point, including the zero-height shared locus. -/
theorem regularCompatibleHostInwardOffset_map_nhds (z : D) :
    Filter.map Ψ (𝓝 z)=𝓝 (Ψ z) := by
  rcases lt_trichotomy 0 (Ψ z).val.2 with hp | hz | hn
  · exact F.offsetOpen_map_nhds_positive i htame hΓ ha haR hL hcover hmargin hb z hp
  · have he := F.regularCompatibleHostOffset_exterior_of_target_zero i htame hΓ ha haR hL hcover hmargin hb z hz.symm
    exact F.offsetOpen_map_nhds_exterior i htame hΓ ha haR hL hcover hmargin hb z he.1 he.2
  · exact F.offsetOpen_map_nhds_negative i htame hΓ ha haR hL hcover hmargin hb z hn

/-- Openness is derived from the concrete piece collars, rather than assumed
as part of the definition of the source-valued normal displacement. -/
theorem isOpenMap_regularCompatibleHostInwardOffset : IsOpenMap Ψ :=
  IsOpenMap.of_nhds_le (fun z =>
    (F.regularCompatibleHostInwardOffset_map_nhds i htame hΓ ha haR hL hcover hmargin hb z).ge)

/-- The existing topology on the actual source identifies the complete
quantitative normal strip with an open subset of the original host. -/
theorem isOpenEmbedding_regularCompatibleHostInwardOffset : Topology.IsOpenEmbedding Ψ :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨F.continuous_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb,
      F.regularCompatibleHostInwardOffset_injective i htame hΓ ha haR hL hcover hmargin hb,
      F.isOpenMap_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.map_nhds_eq_of_collar_models,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetBase_positive_of_target_positive,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetBase_negative_of_target_negative,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffset_exterior_of_target_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_map_nhds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpenMap_regularCompatibleHostInwardOffset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpenEmbedding_regularCompatibleHostInwardOffset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
