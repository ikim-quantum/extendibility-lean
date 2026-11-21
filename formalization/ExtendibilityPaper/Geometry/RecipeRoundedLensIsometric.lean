import ExtendibilityPaper.Geometry.CodimensionOneAmbientIsometry
import ExtendibilityPaper.Geometry.RecipeRoundedLensOriented
import ExtendibilityPaper.Geometry.NormalizedReplacementPatchInclusions

/-!
# Isometric normalized sheets with their exact physical provenance

The raw recipe supplies the half-Lipschitz bounds, matching rim, and strict
graph ordering. A vertical reflection chooses the normal orientation while
retaining the original lower and upper labels. The retained Euclidean
isometry restores the original physical sphere and both entire marked sheets.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry

/-- Flip only the vertical Euclidean coordinate, preserving the L² norm. -/
def verticalEuclideanFlip (n : ℕ) :
    WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (Ambient n × ℝ) :=
  (LinearIsometryEquiv.refl ℝ (Ambient n)).withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)

@[simp] theorem verticalEuclideanFlip_apply (n : ℕ) (z : WithLp 2 (Ambient n × ℝ)) :
    verticalEuclideanFlip n z = WithLp.toLp 2 (z.fst,-z.snd) := rfl

/-- The maximum-product frame of the flipped isometry is the same actual
frame after the vertical coordinate flip. -/
theorem maxFrameOfIsometry_verticalEuclideanFlip {n : ℕ}
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    maxFrameOfIsometry ((verticalEuclideanFlip n).trans J) =
      verticalCoordinateFlip.trans (maxFrameOfIsometry J) := by
  ext z
  rfl

namespace MicroRecipe.StandardNearIdentityRecipe
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)

/-- Ordered smoothing inputs and their genuine Euclidean frame, all derived
from the raw recipe. Neither orientation nor graph ordering is an assumption. -/
theorem exists_orderedIsometricRoundedLensData :
    ∃ J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1),
      (∀ x, J (WithLp.toLp 2 (x,0)) = p.horizontal x) ∧
      ∃ hf : LipschitzOnWith (1/2)
        (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower x-(x,0))
        (closedBall (0 : Ambient n) 1),
      ∃ hg : LipschitzOnWith (1/2)
        (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper x-(x,0))
        (closedBall (0 : Ambient n) 1),
      EqOn (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
        (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) (sphere (0 : Ambient n) 1) ∧
      (∀ z ∈ diskSheetBaseHomeomorph _ hf '' ball (0 : Ambient n) 1,
        diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z) := by
  let J := codimensionOneAmbientIsometry p.horizontal
  let e := maxFrameOfIsometry J
  have he (x : Ambient n) : e (x,0) = p.horizontal x :=
    codimensionOneAmbientIsometry_horizontal p.horizontal x
  let hf := p.coordinateSheet_nearflat e he (maxFrameOfIsometry_symm_dist_le J)
    p.lens.lower p.lower_nearflat
  let hg := p.coordinateSheet_nearflat e he (maxFrameOfIsometry_symm_dist_le J)
    p.lens.upper p.upper_nearflat
  have hfg := p.coordinateSheets_rim e
  rcases diskSheetGraphHeight_order_of_sphere_injective hf hg hfg
    (p.coordinateSheets_sphere_injective e) with horder | horder
  · exact ⟨J,he,hf,hg,hfg,horder⟩
  · let J' := (verticalEuclideanFlip n).trans J
    have he' (x : Ambient n) : J' (WithLp.toLp 2 (x,0)) = p.horizontal x := by
      change J (WithLp.toLp 2 (x,-(0 : ℝ))) = p.horizontal x
      rw [neg_zero]
      exact codimensionOneAmbientIsometry_horizontal p.horizontal x
    have heq : maxFrameOfIsometry J' = verticalCoordinateFlip.trans e :=
      maxFrameOfIsometry_verticalEuclideanFlip J
    have hf' : LipschitzOnWith (1/2)
        (fun x => p.coordinateSheet (maxFrameOfIsometry J') p.lens.lower x-(x,0))
        (closedBall (0 : Ambient n) 1) := by
      rw [heq,p.coordinateSheet_flip]
      exact verticalCoordinateFlip_nearflat hf
    have hg' : LipschitzOnWith (1/2)
        (fun x => p.coordinateSheet (maxFrameOfIsometry J') p.lens.upper x-(x,0))
        (closedBall (0 : Ambient n) 1) := by
      rw [heq,p.coordinateSheet_flip]
      exact verticalCoordinateFlip_nearflat hg
    refine ⟨J',he',hf',hg',p.coordinateSheets_rim _,?_⟩
    intro z hz
    simp only [heq,p.coordinateSheet_flip] at hz ⊢
    rw [diskSheetBaseHomeomorph_flip hf] at hz
    rw [diskSheetGraphHeight_flip hf,diskSheetGraphHeight_flip hg]
    exact neg_lt_neg (horder z hz)

/-- Undo the normalized target coordinate choice by an actual ambient
linear isometry. Physical dilation is applied separately at p.scale. -/
def coordinateRotation
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1) :=
  (SmoothedRoundedLens.ambientEquiv n).symm.trans J

/-- The normalized raw sphere restores exactly the original physical
sphere at the original source parameter, with no change of marked sheets. -/
theorem coordinateBoundary_physical
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1))
    (z : RoundBall.Boundary (n+1)) :
    p.scale • coordinateRotation J (NormalizedSmoothReplacement.rawBoundaryMap n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) z) =
      p.sphereMap (CanonicalAmbientSplit.boundaryHomeomorph n z) := by
  simp only [coordinateRotation,NormalizedSmoothReplacement.rawBoundaryMap,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  change p.scale • maxFrameOfIsometry J (gluedDiskSphereMap
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper)
      (CanonicalAmbientSplit.boundaryHomeomorph n z)) =
    p.chart (graphSphereMap p.lens.lower p.lens.upper
      (CanonicalAmbientSplit.boundaryHomeomorph n z))
  unfold gluedDiskSphereMap graphSphereMap
  split <;> exact p.coordinateSheet_physical (maxFrameOfIsometry J) _ _

/-- The complete lower raw patch, after the actual similarity, is the
original recipe's physical lower sheet. -/
theorem coordinateLowerPatch_physical
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    (fun x => p.scale • coordinateRotation J x) ''
      NormalizedSmoothReplacement.rawLowerPatch n
        (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
        (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) = p.lowerSheet := by
  rw [NormalizedSmoothReplacement.rawLowerPatch,image_image]
  have heq : (fun x => p.scale • coordinateRotation J (NormalizedSmoothReplacement.rawBoundaryMap n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) x)) =
      p.sphereMap ∘ CanonicalAmbientSplit.boundaryHomeomorph n :=
    funext (p.coordinateBoundary_physical J)
  rw [heq,image_comp,CanonicalAmbientSplit.boundaryHomeomorph_lower,p.image_lowerHemisphere]

/-- The entire upper patch is restored with its original upper label. -/
theorem coordinateUpperPatch_physical
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    (fun x => p.scale • coordinateRotation J x) ''
      NormalizedSmoothReplacement.rawUpperPatch n
        (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
        (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) = p.upperSheet := by
  rw [NormalizedSmoothReplacement.rawUpperPatch,image_image]
  have heq : (fun x => p.scale • coordinateRotation J (NormalizedSmoothReplacement.rawBoundaryMap n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) x)) =
      p.sphereMap ∘ CanonicalAmbientSplit.boundaryHomeomorph n :=
    funext (p.coordinateBoundary_physical J)
  rw [heq,image_comp,CanonicalAmbientSplit.boundaryHomeomorph_upper,p.image_upperHemisphere]

end MicroRecipe.StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.verticalEuclideanFlip,
      ``ExtendibilityPaper.Geometry.verticalEuclideanFlip_apply,
      ``ExtendibilityPaper.Geometry.maxFrameOfIsometry_verticalEuclideanFlip,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_orderedIsometricRoundedLensData,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateRotation,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateBoundary_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateLowerPatch_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateUpperPatch_physical] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
