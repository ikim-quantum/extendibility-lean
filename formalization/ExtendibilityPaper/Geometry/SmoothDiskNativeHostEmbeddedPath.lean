import ExtendibilityPaper.Geometry.SmoothDiskHostOuterReference
import ExtendibilityPaper.Geometry.TameRelativeReparametrizationTopology
import ExtendibilityPaper.Geometry.WorkingCollarReparametrization
import ExtendibilityPaper.Geometry.TameParameterBuffer

/-! Transport onto native source coordinates retains the full fixed collar,
actual completion embedding, and literal selected-witness physical image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open TameParameterSpace TameRelative WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N'] [T2Space M]
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'}
variable (e : SmoothBoundaryReparametrization b' b) {R : ℝ} {K : Set N} {K' : Set N'}
variable (F : Reference b R K) (he : e.boundary ⁻¹' K=K') (hK' : IsClopen K')

abbrev nativePullbackReference : Reference b' R K' :=
  (e.reference F).restrictFixed he.symm.subset hK'

def toNativeRegion (p : Region (e.nativePullbackReference F he hK')) : Region F :=
  (e.regionHomeomorph F).symm ⟨p.val,by
    constructor
    · intro n hn
      exact p.property.1 n (he ▸ hn)
    · intro n hn
      exact p.property.2 (he ▸ hn)⟩

@[simp] theorem toNativeRegion_val (p : Region (e.nativePullbackReference F he hK')) :
    (e.toNativeRegion F he hK' p).val=e.symm.point p.val := rfl

theorem continuous_toNativeRegion : Continuous (e.toNativeRegion F he hK') :=
  (e.symm.continuous_point.comp continuous_subtype_val).subtype_mk _

@[simp] theorem toNativeRegion_base :
    e.toNativeRegion F he hK' (Region.basePoint (e.nativePullbackReference F he hK'))=
      Region.basePoint F := by
  apply Subtype.ext
  exact e.point_symm_point F.base

def nativePath {q : Region (e.nativePullbackReference F he hK')}
    (γ : Path (Region.basePoint (e.nativePullbackReference F he hK')) q) :
    Path (Region.basePoint F) (e.toNativeRegion F he hK' q) :=
  (γ.map (e.continuous_toNativeRegion F he hK')).cast (e.toNativeRegion_base F he hK').symm rfl

@[simp] theorem nativePath_val {q : Region (e.nativePullbackReference F he hK')}
    (γ : Path (Region.basePoint (e.nativePullbackReference F he hK')) q) (t : unitInterval) :
    ((e.nativePath F he hK' γ) t).val=e.symm.point (γ t).val := rfl

theorem native_completedMap (p : Region (e.nativePullbackReference F he hK')) (a : ℝ) :
    (e.toNativeRegion F he hK' p).val.completedMap a =
      p.val.completedMap a ∘ (completionHomeomorph e a).symm := by
  funext z
  exact (completedMap_completionHomeomorph e.symm a p.val z).symm

theorem native_completedMap_isClosedEmbedding
    (p : Region (e.nativePullbackReference F he hK')) (a : ℝ)
    (hp : IsClosedEmbedding (p.val.completedMap a)) :
    IsClosedEmbedding ((e.toNativeRegion F he hK' p).val.completedMap a) := by
  rw [e.native_completedMap F he hK']
  exact hp.comp (completionHomeomorph e a).symm.isClosedEmbedding

/-- The same physical data guard covers the reparametrized completion. -/
theorem native_hasDataBuffer
    (p : Region (e.nativePullbackReference F he hK')) (a : ℝ)
    (U : Set (Ambient d)) (hp : p.val.HasDataBuffer U a) :
    (e.toNativeRegion F he hK' p).val.HasDataBuffer U a := by
  intro z
  rw [e.native_completedMap F he hK']
  exact hp ((completionHomeomorph e a).symm z)

theorem native_selectedWitness_image
    (p : Region (e.nativePullbackReference F he hK')) (a w : ℝ) :
    (e.toNativeRegion F he hK' p).val.completedMap a '' selectedWitnessRegion b a K w =
      p.val.completedMap a '' selectedWitnessRegion b' a K' w := by
  rw [e.native_completedMap F he hK',image_comp]
  have himage := completionHomeomorph_image_selectedWitnessRegion e a K w
  rw [he] at himage
  rw [←himage]
  simp only [image_image,Homeomorph.symm_apply_apply]


omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N'] in
theorem source_symm_mem_pullback_collar {x : M} (hx : x∈F.collar.region) :
    e.source.symm x∈(e.nativePullbackReference F he hK').collar.region := by
  obtain ⟨z,rfl⟩ := hx
  have hz : e.boundary.symm z.1.val∈K' := by
    rw [←he]
    simpa only [mem_preimage,Diffeomorph.apply_symm_apply] using z.1.property
  refine ⟨(⟨e.boundary.symm z.1.val,hz⟩,z.2),?_⟩
  change e.source.symm (F.collar.map (⟨e.boundary (e.boundary.symm z.1.val),_⟩,z.2))=
    e.source.symm (F.collar.map z)
  congr 2
  apply Prod.ext
  · exact Subtype.ext (e.boundary.apply_symm_apply z.1.val)
  · rfl

theorem nativePath_fixed {q : Region (e.nativePullbackReference F he hK')}
    (γ : Path (Region.basePoint (e.nativePullbackReference F he hK')) q)
    (hfixed : ∀t,EqOn (γ t).val.f.map (e.nativePullbackReference F he hK').base.f.map
      (e.nativePullbackReference F he hK').collar.region) :
    ∀t,EqOn ((e.nativePath F he hK' γ) t).val.f.map F.base.f.map F.collar.region := by
  intro t x hx
  change (γ t).val.f.map (e.source.symm x)=F.base.f.map x
  rw [hfixed t (e.source_symm_mem_pullback_collar F he hK' hx)]
  exact congrArg F.base.f.map (e.source.apply_symm_apply x)


/-- A proved reference equality transports an already constructed path and
all endpoint witness geometry onto the native source. -/
theorem exists_native_path_of_reference_eq
    (G : Reference b' R K') (hG : G=e.nativePullbackReference F he hK')
    {q : Region G} (γ : Path (Region.basePoint G) q)
    (hfixed : ∀t,EqOn (γ t).val.f.map G.base.f.map G.collar.region)
    (a w : ℝ) (hemb : IsClosedEmbedding (q.val.completedMap a))
    (Ω : Set (Ambient d))
    (hΩ : q.val.completedMap a '' selectedWitnessRegion b' a K' w ⊆ Ω) :
    ∃ q' : Region F, ∃ γ' : Path (Region.basePoint F) q',
      q'.val=e.symm.point q.val ∧
      (∀t,(γ' t).val=e.symm.point (γ t).val) ∧
      (∀t,EqOn (γ' t).val.f.map F.base.f.map F.collar.region) ∧
      IsClosedEmbedding (q'.val.completedMap a) ∧
      q'.val.completedMap a '' selectedWitnessRegion b a K w ⊆ Ω := by
  subst G
  refine ⟨e.toNativeRegion F he hK' q,e.nativePath F he hK' γ,rfl,fun _ => rfl,
    e.nativePath_fixed F he hK' γ hfixed,
    e.native_completedMap_isClosedEmbedding F he hK' q a hemb,?_⟩
  rw [e.native_selectedWitness_image F he hK']
  exact hΩ

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.nativePullbackReference,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.toNativeRegion,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.continuous_toNativeRegion,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.toNativeRegion_base,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.nativePath,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.nativePath_val,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.native_completedMap,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.native_completedMap_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.native_selectedWitness_image,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.native_hasDataBuffer,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.source_symm_mem_pullback_collar,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.nativePath_fixed,
    ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.exists_native_path_of_reference_eq] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
