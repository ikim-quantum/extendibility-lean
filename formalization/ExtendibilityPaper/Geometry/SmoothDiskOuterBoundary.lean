import ExtendibilityPaper.Geometry.SmoothDiskOuterNeighborhood
import ExtendibilityPaper.Geometry.NormalOffsetEmbedding

/-!
# The actual smooth boundary of a filled-disk neighborhood

The frontier of the full closed metric neighborhood is exactly the outward
parallel hypersurface, with the original sphere as its actual source. The
ambient motion proves this identification; the parallel-surface derivative
and normal-tube estimates give its smooth geometric regularity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The literal outward parallel sphere. -/
def outerBoundaryMap (s : ℝ) :
    C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 d, Ambient d⟯ :=
  ⟨F.toImmersedRegion.normalOffset (F.outwardNormal normal hR hTube) s,
    F.toImmersedRegion.normalOffset_contMDiff _ s⟩

@[simp] theorem outerBoundaryMap_apply (s : ℝ) (x : RoundBall.Boundary d) :
    F.outerBoundaryMap normal hR hTube s x =
      F.boundaryMap x + s • (F.outwardNormal normal hR hTube).map x := rfl

theorem outerNeighborhoodMotion_boundary {s : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (x : RoundBall.Boundary d) :
    F.outerNeighborhoodMotion normal hR hTube hs hsR (F.boundaryMap x) =
      F.outerBoundaryMap normal hR hTube s x := by
  have ht : |(0 : ℝ)| < R := by simpa using hR
  have h := F.outwardBandMotion_apply_normalRay normal hR hTube
    (show 0 < (s+R)/2 by linarith) (show (s+R)/2 < R by linarith)
    (show |s| < (s+R)/2 by rw [abs_of_nonneg hs]; linarith) x 0 ht
  rw [normalRay_zero,NormalGraphReparametrization.reparametrize_zero] at h
  rw [outerBoundaryMap_apply]
  change F.outwardBandMotion normal hR hTube _ _ _ (F.boundaryMap x) =
    F.normalRay (F.outwardNormal normal hR hTube) x s
  exact h

/-- The full outer buffer has this actual smooth sphere as its frontier. -/
theorem frontier_cthickening_image_eq_outerBoundary {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    frontier (cthickening s F.image) = range (F.outerBoundaryMap normal hR hTube s) := by
  let H := F.outerNeighborhoodMotion normal hR hTube hs hsR
  calc
    frontier (cthickening s F.image) = H '' frontier F.image := by
      rw [H.image_frontier]
      exact congrArg frontier (F.outerNeighborhoodMotion_image normal hR hTube hs hsR).symm
    _ = range (fun x => H (F.boundaryMap x)) := by
      rw [← F.boundaryMap_range_eq_frontier]
      exact (range_comp _ _).symm
    _ = range (F.outerBoundaryMap normal hR hTube s) := by
      congr 1
      funext x
      exact F.outerNeighborhoodMotion_boundary normal hR hTube hs hsR x

theorem outerBoundaryMap_isClosedEmbedding {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    IsClosedEmbedding (F.outerBoundaryMap normal hR hTube s) :=
  F.toImmersedRegion.normalOffset_isClosedEmbedding _
    (F.outwardNormal_normalTube_injOn normal hR hTube)
    (by simpa only [abs_of_nonneg hs] using hsR)

/-- A literal sphere-to-frontier homeomorphism, using the actual offset map. -/
def outerBoundaryHomeomorph {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    RoundBall.Boundary d ≃ₜ frontier (cthickening s F.image) :=
  (F.outerBoundaryMap_isClosedEmbedding normal hR hTube hs hsR).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (F.frontier_cthickening_image_eq_outerBoundary normal hR hTube hs hsR).symm)

@[simp] theorem outerBoundaryHomeomorph_apply {s : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (x : RoundBall.Boundary d) :
    (F.outerBoundaryHomeomorph normal hR hTube hs hsR x).val =
      F.outerBoundaryMap normal hR hTube s x := rfl

theorem outerBoundaryMap_differential_injective
    (hc : F.toImmersedRegion.CurvatureBound normal R) {s : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (x : RoundBall.Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (F.outerBoundaryMap normal hR hTube s) x) :=
  (F.outwardNormal_curvatureBound normal hR hTube hc).normalOffset_differential_injective
    (by simpa only [abs_of_nonneg hs] using hsR) x

/-- The full remaining normal strip is embedded around the actual outer frontier. -/
theorem outerBoundaryMap_normalTube_injOn {s : ℝ} (hs : 0 ≤ s) :
    InjOn (fun p : RoundBall.Boundary d × ℝ =>
      F.outerBoundaryMap normal hR hTube s p.1 +
        p.2 • (F.outwardNormal normal hR hTube).map p.1)
      (univ ×ˢ Ioo (-(R-s)) (R-s)) := by
  simp only [outerBoundaryMap_apply]
  simpa only [abs_of_nonneg hs,ImmersedRegion.normalOffset,boundaryMap] using
    F.toImmersedRegion.normalOffset_normalTube_injOn _
      (F.outwardNormal_normalTube_injOn normal hR hTube) s

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodMotion_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_cthickening_image_eq_outerBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_differential_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_normalTube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
