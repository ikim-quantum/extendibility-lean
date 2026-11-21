import ExtendibilityPaper.Geometry.QuarterNeighborhoodSmoothing
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import ExtendibilityPaper.Geometry.SmoothDistanceNormalCoordinates

/-!
# The constructed smooth boundary of the quarter-neighborhood

This uses the actual regular-level atlas. Its physical inclusion and unit
normal are smooth maps, and the shape bound and global normal-tube injection
are consequences of the original set's reach. The boundary is the literal
frontier of the compact smoothed region.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.QuarterNeighborhood

variable {d : ℕ} {S : Set (Ambient d)}
  (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : Ambient d,p ∈ S ∧ dist z p = infDist z S)
  {a : ℝ} (ha : 0 < a) (haR : a ≤ R/2)

abbrev Boundary (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) :=
  {x : Ambient d | definingFunction S a ha x = a/4}

include hS R hreach haR in
theorem boundary_regular (x : Boundary S a ha) :
    0 < ‖fderiv ℝ (definingFunction S a ha) x.val‖ := by
  have h := smoothDistance_level_regular hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith) x.property
  exact (by norm_num : (0:ℝ)<1/2).trans_le h.1

@[instance_reducible] def boundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (Boundary S a ha) :=
  SmoothLevel.levelChartedSpace (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

theorem boundary_isManifold :
    letI := boundaryChartedSpace hS R hreach ha haR
    IsManifold (𝓡 (d-1)) ∞ (Boundary S a ha) :=
  SmoothLevel.level_isManifold (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

def boundaryMap :
    letI := boundaryChartedSpace hS R hreach ha haR
    C^∞⟮𝓡 (d-1), Boundary S a ha; 𝓡 d, Ambient d⟯ := by
  letI := boundaryChartedSpace hS R hreach ha haR
  exact ⟨Subtype.val, SmoothLevel.contMDiff_level_coe (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)⟩

theorem boundaryMap_range :
    range (boundaryMap hS R hreach ha haR) = frontier (region S a ha) := by
  change range (Subtype.val : Boundary S a ha → Ambient d) = _
  rw [Subtype.range_coe_subtype,frontier_region hS R hreach ha haR]
  rfl

theorem boundaryMap_isClosedEmbedding :
    IsClosedEmbedding (boundaryMap hS R hreach ha haR) :=
  SmoothLevel.isClosedEmbedding_level_coe (contDiff_definingFunction S a ha)

theorem boundaryMap_derivative_injective (x : Boundary S a ha) :
    letI := boundaryChartedSpace hS R hreach ha haR
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (boundaryMap hS R hreach ha haR) x) :=
  SmoothLevel.mfderiv_level_coe_injective (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR) x

def normalMap :
    letI := boundaryChartedSpace hS R hreach ha haR
    C^∞⟮𝓡 (d-1), Boundary S a ha; 𝓡 d, Ambient d⟯ :=
  SmoothLevel.levelNormalMap (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

theorem normalMap_norm (x : Boundary S a ha) :
    ‖normalMap hS R hreach ha haR x‖ = 1 :=
  SmoothLevel.norm_normal _ (boundary_regular hS R hreach ha haR x)

theorem normalMap_orthogonal (x : Boundary S a ha) :
    letI := boundaryChartedSpace hS R hreach ha haR
    ∀ v : TangentSpace (𝓡 (d-1)) x,
      @inner ℝ (Ambient d) _
        (mfderiv (𝓡 (d-1)) (𝓡 d) (boundaryMap hS R hreach ha haR) x v)
        (normalMap hS R hreach ha haR x) = 0 :=
  SmoothLevel.level_normal_orthogonal (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR) x

/-- The shape bound uses the actual manifold derivatives of the two maps. -/
theorem normalMap_curvature (x : Boundary S a ha) :
    letI := boundaryChartedSpace hS R hreach ha haR
    ∀ v : TangentSpace (𝓡 (d-1)) x,
      (a/128) * @norm (Ambient d) _
        (mfderiv (𝓡 (d-1)) (𝓡 d) (normalMap hS R hreach ha haR) x v) ≤
      @norm (Ambient d) _
        (mfderiv (𝓡 (d-1)) (𝓡 d) (boundaryMap hS R hreach ha haR) x v) := by
  let := boundaryChartedSpace hS R hreach ha haR
  intro v
  change (a/128) * @norm (Ambient d) _
    (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : Boundary S a ha =>
      SmoothLevel.normal (definingFunction S a ha) z.val) x v) ≤
    @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d)
      (fun z : Boundary S a ha => z.val) x v)
  have hx : x.val ∈ frontier (region S a ha) := by
    rw [frontier_region hS R hreach ha haR]
    exact x.property
  have hb := SmoothLevel.level_normal_derivative_bound (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR) x (frontier_regular hS R hreach ha haR hx).2.2 v
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a/128)
  have hc : (a/128)*(128/a) = 1 := by field_simp
  simpa only [normalMap, SmoothLevel.levelNormalMap, boundaryMap,
    mul_assoc,← mul_assoc (a/128) (128/a),hc,one_mul] using hh

theorem normalMap_tube_injOn :
    InjOn (NormalTube.normalMap (boundaryMap hS R hreach ha haR)
      (normalMap hS R hreach ha haR)) (univ ×ˢ Ioo (-(a/512)) (a/512)) := by
  intro p hp q hq he
  have h := smoothDistanceNormalTube_injOn hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith)
  have hh : (p.1.val,p.2) = (q.1.val,q.2) := h
    (show (p.1.val,p.2) ∈ {x : Ambient d | smoothDistance S (radius a) (radius_pos ha) x = a/4} ×ˢ
      Ioo (-(a/4/128)) (a/4/128) from
        ⟨p.1.property, by simpa only [show a/4/128 = a/512 by ring] using hp.2⟩)
    (show (q.1.val,q.2) ∈ {x : Ambient d | smoothDistance S (radius a) (radius_pos ha) x = a/4} ×ˢ
      Ioo (-(a/4/128)) (a/4/128) from
        ⟨q.1.property, by simpa only [show a/4/128 = a/512 by ring] using hq.2⟩) he
  exact Prod.ext (Subtype.ext (congrArg (fun z : Ambient d × ℝ => z.1) hh))
    (congrArg (fun z : Ambient d × ℝ => z.2) hh)

end ExtendibilityPaper.Geometry.QuarterNeighborhood

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundary_isManifold,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundaryMap,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundaryMap_range,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundaryMap_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.boundaryMap_derivative_injective,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.normalMap,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.normalMap_norm,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.normalMap_orthogonal,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.normalMap_curvature,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.normalMap_tube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
