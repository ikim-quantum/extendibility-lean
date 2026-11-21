import ExtendibilityPaper.SectionNine.BridgeFrameEndOccurrence
import ExtendibilityPaper.SectionSeven.RegularHomotopy
import ExtendibilityPaper.Geometry.FixedBoundaryNormalFamily
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! A regular deformation carrying just an outer face preserves its inward
side. Other material sheets may pass through the same physical filling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}

theorem inward_ray_of_material_side (u : f.InnerNormalCollar ν R) (hR : 0<R)
    (n : N) {D : Set (Ambient d)} (side : ∀ᶠ x in 𝓝 (f.boundary.inclusion n), f.map x∈D) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap n-s • ν.map n∈D := by
  let γ (s : ℝ) := (n,WorkingCollar.inwardHalf s)
  have cγ : Continuous γ := continuous_const.prodMk WorkingCollar.continuous_inwardHalf
  have z : γ 0=(n,0) := Prod.ext rfl (WorkingCollar.inwardHalf_eq_zero le_rfl)
  have ins : γ 0∈u.chart.source := z ▸ u.boundary_mem_source hR _
  have e : u.chart (γ 0)=f.boundary.inclusion n := z ▸ u.boundary_eq _
  have lift := (u.chart.continuousAt ins).comp cγ.continuousAt
  have obs : ∀ᶠ s in 𝓝 (0:ℝ), f.map (u.chart (γ s))∈D := lift (e.symm ▸ side)
  have src : ∀ᶠ s in 𝓝 (0:ℝ), γ s∈u.chart.source := cγ.continuousAt (u.chart.open_source.mem_nhds ins)
  filter_upwards [obs.filter_mono nhdsWithin_le_nhds,
    src.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s hs hin pos
  have eq := u.normal_formula (γ s) hin
  change f.map (u.chart (γ s))=f.boundaryMap n-max 0 s • ν.map n at eq
  rw [max_eq_right pos.le] at eq
  exact eq ▸ hs

theorem material_side_of_inward_rays (u : f.InnerNormalCollar ν R) (hR : 0<R)
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j)) (F : SmoothDiskEmbedding d)
    (face : range (f.boundaryMap ∘ j)=frontier F.image)
    (inside : ∀ k, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j k)-s • ν.map (j k)∈F.image)
    (k : RoundBall.Boundary d) :
    ∀ᶠ x in 𝓝 (f.boundary.inclusion (j k)), f.map x∈F.image := by
  obtain ⟨a,ha,tame⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F)
    (F.map.contMDiff.comp contMDiff_snd)
  obtain ⟨_,nF,_,tube⟩ := tame 0
  let z : N × EuclideanHalfSpace 1 := (j k,0)
  have start : z∈u.chart.source := u.boundary_mem_source hR _
  rw [←u.boundary_eq (j k),← u.chart.map_nhds_eq start]
  change ∀ᶠ p in 𝓝 z, f.map (u.chart p)∈F.image
  have depth : Continuous (fun p : N × EuclideanHalfSpace 1 => collarParameter p) :=
    (PiLp.continuous_apply 2 _ (0:Fin 1)).comp (continuous_subtype_val.comp continuous_snd)
  filter_upwards [u.chart.open_source.mem_nhds start, (jo.preimage continuous_fst).mem_nhds
    (show z.1 ∈ range j from mem_range_self k), depth.continuousAt
    (gt_mem_nhds (show collarParameter z<a from ha))] with p hp hit small
  obtain ⟨m,hm⟩ := hit
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  obtain ⟨y,hy⟩ := feet.symm ▸ mem_range_self (f:=f.boundaryMap ∘ j) m
  have norm := matched_outer_normal F j jo face ν inside nF ha tube y m hy
  have pos := collarParameter_nonneg p
  have occ := (F.outwardNormal_mem_image_iff nF ha tube y (t := -collarParameter p)
    (by rwa [abs_neg,abs_of_nonneg pos])).mpr (neg_nonpos.mpr pos)
  change F.boundaryMap y+(-collarParameter p) • _ ∈ F.image at occ
  rw [u.normal_formula p hp,← hm]
  simpa only [hy,comp_apply,norm,neg_smul,sub_eq_add_neg] using occ

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N}

/-- Joint smoothness of the regular path and of the ambient face track suffices
for the moving filling to occupy the inward material germ at every time. -/
theorem tracked_face_preserves_inward_side (p : Point b R)
    (G : ℝ → ImmersedRegion d M N)
    (smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (G z.1).map z.2))
    (A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (sA : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2))
    (A₀ : ∀ x, A 0 x=x) (G₀ : ∀ x, (G 0).map x=p.f.map x)
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j)) (F : SmoothDiskEmbedding d)
    (face : range (p.f.boundaryMap ∘ j)=frontier F.image)
    (inside : ∀ k, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j k)-s • p.normal.map (j k)∈F.image)
    (track : ∀ t k, (G t).map (b.inclusion (j k))=A t (p.f.boundaryMap (j k))) :
    ∀ t : unitInterval, ∀ k, ∀ᶠ x in 𝓝 (b.inclusion (j k)), (G t.val).map x∈A t.val '' F.image := by
  let T (t : unitInterval) := (G t.val).postcompose (A t.val).symm
  have si := Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family A sA
  have sm : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (T z.1).map z.2) := by
    have time : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞ (fun z : unitInterval × M => z.1.val) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    exact si.contMDiff.comp ((time.prodMk_space (smooth.comp (time.prodMk contMDiff_snd))))
  obtain ⟨e,he,_,w,cw,phys⟩ := SectionSeven.RegularHomotopy.compact_family p T sm
  have raw (t : unitInterval) (x : M) : (w t).f.map x=(A t.val).symm ((G t.val).map x) := phys t x
  have at0 (x : M) : (w 0).f.map x=p.f.map x := by
    rw [raw]
    change (A 0).symm ((G 0).map x)=p.f.map x
    rw [G₀]
    apply (A 0).injective
    exact ((A 0).apply_symm_apply _).trans (A₀ _).symm
  have rim (t : unitInterval) (k) : (w t).f.boundaryMap (j k)=p.f.boundaryMap (j k) := by
    change (w t).f.map ((w t).f.boundary.inclusion _) = _
    rw [(w t).boundary_eq,raw,track,Diffeomorph.symm_apply_apply]
  have eqrim (t : unitInterval) : (w t).f.boundaryMap ∘ j = p.f.boundaryMap ∘ j := funext (rim t)
  have fw (t : unitInterval) : range ((w t).f.boundaryMap ∘ j)=frontier F.image := eqrim t ▸ face
  have initial (k) := material_side_of_inward_rays p.collar p.positive j jo F face inside k
  have ray₀ (k) : ∀ᶠ s in 𝓝[>] (0:ℝ), (w 0).f.boundaryMap (j k)-s • (w 0).normal.map (j k)∈F.image := by
    apply inward_ray_of_material_side (w 0).collar he
    simpa only [(w 0).boundary_eq,← p.boundary_eq,at0] using initial k
  intro t k
  have ray (m) : ∀ᶠ s in 𝓝[>] (0:ℝ), (w t).f.boundaryMap (j m)-s • (w t).normal.map (j m)∈F.image := by
    have norm := Point.normal_eq_of_boundary_stationary w isPreconnected_univ cw.continuousOn
      (mem_univ (0:unitInterval)) (mem_univ t) jo (fun s _ x hx => by
        obtain ⟨z,rfl⟩ := hx; exact (rim s z).trans (rim 0 z).symm) (mem_range_self m)
    simpa only [rim,norm] using ray₀ m
  have obs := material_side_of_inward_rays (w t).collar he j jo F (fw t) ray k
  rw [(w t).boundary_eq] at obs
  filter_upwards [obs] with x hx
  exact ⟨_,(raw t x) ▸ hx,(A t.val).apply_symm_apply _⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
