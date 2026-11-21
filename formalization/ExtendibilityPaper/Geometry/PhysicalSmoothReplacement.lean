import ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! # The actual smooth replacement at a physical scale

The normalized smoothing parameter is the physical thickness divided by
the positive spatial scale. The disk and its comparison map are the same
normalized construction, with its physical target restored by a similarity.
Neither tameness nor reach is supplied as a hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.PhysicalSmoothReplacement
open SmoothedRoundedLens

variable (d : ℕ) (δ r : ℝ) (hδ : 0<δ) (hr : 0<r) (hδr : δ≤r)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (c : Ambient (d+1)) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1))

local notation "F₀" => replacementDiskEmbedding d (δ/r) (div_pos hδ hr)
  ((div_le_one hr).mpr hδr) f g hf hg hfg horder
local notation "u" => NormalizedSmoothReplacement.comparisonMap d (δ/r) (div_pos hδ hr)
  ((div_le_one hr).mpr hδr) f g hf hg hfg

/-- Restore the actual physical target of the single normalized disk. -/
def diskEmbedding : SmoothDiskEmbedding (d+1) := (F₀).similarity c r hr L

/-- The comparison retains exactly the original sphere parameters. -/
def comparisonMap : C(RoundBall.Boundary (d+1), RoundBall.Boundary (d+1)) := u

/-- The original unsmoothed physical boundary, with the same marked sheets. -/
def rawBoundaryMap (p : RoundBall.Boundary (d+1)) : Ambient (d+1) :=
  c+r • L (NormalizedSmoothReplacement.rawBoundaryMap d f g p)

local notation "F" => diskEmbedding d δ r hδ hr hδr f g hf hg hfg horder c L
local notation "R" => 2*smoothedReplacementConstant d*δ

@[simp] theorem diskEmbedding_map (x : RoundBall.Source (d+1)) :
    (F).map x = c+r • L ((F₀).map x) := rfl

theorem diskEmbedding_isTameBoundary : (F).IsTameBoundary R := by
  have h := SmoothDiskEmbedding.IsTameBoundary.similarity (F₀) c r hr L
    (replacementDiskEmbedding_isTameBoundary d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg horder)
  have he : r*(2*smoothedReplacementConstant d*(δ/r))=R := by field_simp
  rw [he] at h
  exact h

theorem diskEmbedding_equator_hasReach : HasReach ((F).equator (Fin.last d)) R := by
  have h := (F₀).similarity_equator_hasReach c r hr L (Fin.last d)
    (replacementDiskEmbedding_equator_hasReach d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg horder)
  have he : r*(2*smoothedReplacementConstant d*(δ/r))=R := by field_simp
  rw [he] at h
  exact h

/-- The physical approximation error is proportional to physical thickness,
with no coordinate distortion. -/
theorem boundary_error (p : RoundBall.Boundary (d+1)) :
    dist ((F).boundaryMap p) (rawBoundaryMap d r f g c L (u p)) ≤ 3*δ/8 := by
  change dist (c+r • L ((F₀).boundaryMap p))
    (c+r • L (NormalizedSmoothReplacement.rawBoundaryMap d f g (u p))) ≤ _
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.le,L.dist_map]
  have h := mul_le_mul_of_nonneg_left
    (NormalizedSmoothReplacement.boundary_error d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg horder p) hr.le
  have he : r*(3*(δ/r)/8)=3*δ/8 := by field_simp
  rwa [he] at h

/-- The same source comparison keeps both marked hemispheres and is
homotopic to the identity while fixing the whole equator. -/
theorem comparison_spec :
    (comparisonMap d δ r hδ hr hδr f g hf hg hfg).Homotopic (ContinuousMap.id _) ∧
    MapsTo (comparisonMap d δ r hδ hr hδr f g hf hg hfg)
      (RoundBall.lowerHemisphere (Fin.last d)) (RoundBall.lowerHemisphere (Fin.last d)) ∧
    MapsTo (comparisonMap d δ r hδ hr hδr f g hf hg hfg)
      (RoundBall.upperHemisphere (Fin.last d)) (RoundBall.upperHemisphere (Fin.last d)) ∧
    (∀p∈RoundBall.coordinateEquator (Fin.last d),
      comparisonMap d δ r hδ hr hδr f g hf hg hfg p=p) :=
  ⟨NormalizedSmoothReplacement.comparisonMap_homotopic_id d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg,
    NormalizedSmoothReplacement.comparisonMap_preserves_lower d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg,
    NormalizedSmoothReplacement.comparisonMap_preserves_upper d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg,
    NormalizedSmoothReplacement.comparisonMap_fixes_equator d (δ/r) (div_pos hδ hr)
      ((div_le_one hr).mpr hδr) f g hf hg hfg⟩

end ExtendibilityPaper.Geometry.PhysicalSmoothReplacement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.comparisonMap,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.rawBoundaryMap,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding_map,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding_isTameBoundary,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding_equator_hasReach,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.boundary_error,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.comparison_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
