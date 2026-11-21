import ExtendibilityPaper.Geometry.TamePointReparametrization
import ExtendibilityPaper.Geometry.TameGrowthLocalLift
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Relabel a regular embedded annulus at its original full tame scale.
Smoothness of the induced parametrization of the boundary is automatic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M'] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡 (d-1)) ∞ N']

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N'] in
theorem smooth_boundary_parameter_lift (f : ImmersedRegion d M N) (v : f.UnitNormal)
    (L : N' → N) (ct : Continuous L) (sm : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (f.boundaryMap ∘ L)) :
    ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ L := by
  intro x
  obtain ⟨e,hx,he,_,_,inv⟩ := f.exists_projectedBoundary_smoothLocalHomeomorph v (L x) (L x) (by simp)
  let π := projectionToHyperplane (v.map (L x)) (v.norm_one _)
  have hs : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,normalHyperplane (v.map (L x))) ∞ ((f.projectedBoundary v (L x)) ∘ L) := π.contDiff.contMDiff.comp sm
  have hit : f.projectedBoundary v (L x) (L x)∈e.target := he hx ▸ e.map_source hx
  have hh := (inv _ hit).contMDiffAt (e.open_target.mem_nhds hit)
  apply (hh.comp x (hs x)).congr_of_eventuallyEq
  filter_upwards [ct.continuousAt (e.open_source.mem_nhds hx)] with y hy
  change L y=e.symm (f.projectedBoundary v (L x) (L y))
  rw [←he hy,e.left_inv hy]

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] in
theorem reparametrize_boundary_of_material (f : ImmersedRegion d M N) (F : ImmersedRegion d M' N')
    (v : f.UnitNormal) (V : F.UnitNormal) (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M' M ∞) :
    ∃ e : SmoothBoundaryReparametrization F.boundary f.boundary, e.source=E := by
  let i := f.boundary.inclusion
  let i' := F.boundary.inclusion
  have hi : ∀ x, E (i' x)∈range i := by
    intro x
    rw [show range i=(𝓡∂ d).boundary M from f.boundary.range_eq]
    have h : i' x∈(𝓡∂ d).boundary M' := F.boundary.range_eq ▸ mem_range_self x
    change i' x∈E ⁻¹' (𝓡∂ d).boundary M
    rwa [E.preimage_boundary (by simp)]
  have hi' : ∀ y, E.symm (i y)∈range i' := by
    intro y
    rw [show range i'=(𝓡∂ d).boundary M' from F.boundary.range_eq]
    have h : i y∈(𝓡∂ d).boundary M := f.boundary.range_eq ▸ mem_range_self y
    change i y∈E.symm ⁻¹' (𝓡∂ d).boundary M'
    rwa [E.symm.preimage_boundary (by simp)]
  let e := f.boundary.embedding.toHomeomorph
  let e' := F.boundary.embedding.toHomeomorph
  let L (x : N') := e.symm ⟨E (i' x),hi x⟩
  let L' (y : N) := e'.symm ⟨E.symm (i y),hi' y⟩
  have ct : Continuous L := e.symm.continuous.comp ((E.continuous.comp i'.contMDiff.continuous).subtype_mk _)
  have ct' : Continuous L' := e'.symm.continuous.comp ((E.symm.continuous.comp i.contMDiff.continuous).subtype_mk _)
  have comm (x : N') : i (L x)=E (i' x) := congrArg Subtype.val (e.apply_symm_apply ⟨_,hi x⟩)
  have comm' (y : N) : i' (L' y)=E.symm (i y) := congrArg Subtype.val (e'.apply_symm_apply ⟨_,hi' y⟩)
  have sm := smooth_boundary_parameter_lift f v L ct
    ((f.map.contMDiff.comp (E.contMDiff.comp F.boundary.inclusion.contMDiff)).congr
      (fun x => congrArg f.map (comm x)))
  have sm' := smooth_boundary_parameter_lift F V L' ct'
    ((F.map.contMDiff.comp (E.symm.contMDiff.comp f.boundary.inclusion.contMDiff)).congr
      (fun y => congrArg F.map (comm' y)))
  let B : Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) N' N ∞ := ⟨⟨L,L',fun x => by
    apply F.boundary.embedding.injective; change i' (L' (L x))=i' x; rw [comm',comm,E.symm_apply_apply],fun y => by
    apply f.boundary.embedding.injective; change i (L (L' y))=i y; rw [comm,comm',E.apply_symm_apply]⟩,sm,sm'⟩
  exact ⟨⟨E,B,fun x => (comm x).symm⟩,rfl⟩
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] in
theorem reparametrize_boundary_of_source (f : ImmersedRegion d M N) (F : ImmersedRegion d M' N')
    (v : f.UnitNormal) (V : F.UnitNormal) (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M' M ∞)
    (phys : ∀ x, F.map x=f.map (E x)) :
    ∃ e : SmoothBoundaryReparametrization F.boundary f.boundary, e.source=E :=
  reparametrize_boundary_of_material f F v V E

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.reparametrize_boundary_of_source
