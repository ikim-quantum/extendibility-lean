import ExtendibilityPaper.Geometry.ImmersedSimilarityCollar
import ExtendibilityPaper.Geometry.TameParameterSpace

/-! Fixed physical similarities act continuously on the genuine C¹ parameter
space, with the geometric radius scaled by the same positive factor. -/
noncomputable section
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (c : Ambient d) (s : ℝ) (hs : 0<s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- The same source and boundary, with the physical immersion, normal,
curvature and genuine inward collar transported by the actual similarity. -/
def similarity (p : Point b R) : Point b (s*R) where
  f := p.f.similarity c s hs L
  boundary_eq := p.boundary_eq
  normal := p.f.similarityNormal c s hs L p.normal
  positive := mul_pos hs p.positive
  curvature := p.f.similarity_curvatureBound c s hs L p.curvature
  collar_exists := ⟨p.collar.similarity s hs c L⟩

@[simp] theorem similarity_map (p : Point b R) (x : M) :
    (similarity c s hs L p).f.map x = c+s • L (p.f.map x) := rfl

@[simp] theorem similarity_normal_map (p : Point b R) (x : N) :
    (similarity c s hs L p).normal.map x = L (p.normal.map x) := rfl

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

/-- Continuity in all four compact-open C¹ coordinates. No compactness or
extra continuity of collar choices is imposed on the parameter family. -/
theorem continuous_similarity : Continuous (similarity c s hs L : Point b R → Point b (s*R)) := by
  let A : C(Ambient d,Ambient d) := ⟨ambientSimilarity c s hs L,(ambientSimilarity c s hs L).continuous⟩
  let N : C(Ambient d,Ambient d) := ⟨L,L.continuous⟩
  let DA : C(TangentBundle (𝓡 d) (Ambient d),TangentBundle (𝓡 d) (Ambient d)) :=
    ⟨tangentMap (𝓡 d) (𝓡 d) (ambientSimilarity c s hs L),
      (ambientSimilarity c s hs L).contMDiff.continuous_tangentMap (by simp)⟩
  have hL : ContMDiff (𝓡 d) (𝓡 d) ∞ L := L.toContinuousLinearEquiv.contDiff.contMDiff
  let DN : C(TangentBundle (𝓡 d) (Ambient d),TangentBundle (𝓡 d) (Ambient d)) :=
    ⟨tangentMap (𝓡 d) (𝓡 d) L,
      hL.continuous_tangentMap (by simp)⟩
  have hmap : Continuous (fun p : Point b R => (similarity c s hs L p).mapContinuous) := by
    convert (ContinuousMap.continuous_postcomp A).comp continuous_mapContinuous using 1
    funext p
    apply ContinuousMap.ext
    intro x
    rfl
  have hn : Continuous (fun p : Point b R => (similarity c s hs L p).normalContinuous) := by
    convert (ContinuousMap.continuous_postcomp N).comp continuous_normalContinuous using 1
    funext p
    apply ContinuousMap.ext
    intro x
    rfl
  have hdf : Continuous (fun p : Point b R => (similarity c s hs L p).tangentContinuous) := by
    convert (ContinuousMap.continuous_postcomp DA).comp continuous_tangentContinuous using 1
    funext p
    apply ContinuousMap.ext
    intro x
    exact congrFun (tangentMap_comp ((ambientSimilarity c s hs L).contMDiff.mdifferentiable (by simp))
      (p.f.map.contMDiff.mdifferentiable (by simp))) x
  have hdn : Continuous (fun p : Point b R => (similarity c s hs L p).normalTangentContinuous) := by
    convert (ContinuousMap.continuous_postcomp DN).comp continuous_normalTangentContinuous using 1
    funext p
    apply ContinuousMap.ext
    intro x
    exact congrFun (tangentMap_comp (hL.mdifferentiable (by simp))
      (p.normal.map.contMDiff.mdifferentiable (by simp))) x
  apply continuous_induced_rng.mpr
  exact hmap.prodMk (hdf.prodMk (hn.prodMk hdn))

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_normal_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_similarity] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
