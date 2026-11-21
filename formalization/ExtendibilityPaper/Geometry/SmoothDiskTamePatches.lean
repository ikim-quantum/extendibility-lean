import ExtendibilityPaper.Geometry.SmoothDiskRecipe
import ExtendibilityPaper.Geometry.NormalTubeHemisphereCollar
import ExtendibilityPaper.Geometry.NormalTubePatchIntersection

/-!
# Actual tame hemisphere patches of a smooth embedded disk

Embedded boundary tameness is the manuscript's curvature bound and global
two-sided normal-tube injection. Equator reach means actual uniqueness of
nearest points in its open metric neighborhood. Hemisphere reach and all
subsequent level collars are derived from those hypotheses.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- Reach at least `R`, expressed by existence and uniqueness of actual
nearest points below `R`. The definition also applies to the empty set. -/
def HasReach {E : Type*} [MetricSpace E] (S : Set E) (R : ℝ) : Prop :=
  ∀ x ∈ thickening R S, ∃! y, y ∈ S ∧ dist x y = infDist x S

namespace SmoothDiskEmbedding

open RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- Embedded hypersurface tameness. This does not presuppose an inward
collar of the whole disk, or any of the desired hemisphere conclusions. -/
def IsTameBoundary (R : ℝ) : Prop :=
  0 < R ∧ ∃ normal : F.toImmersedRegion.UnitNormal,
    F.toImmersedRegion.CurvatureBound normal R ∧
      InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R)

variable {F} {R : ℝ}

theorem IsTameBoundary.mono (h : F.IsTameBoundary R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    F.IsTameBoundary r := by
  obtain ⟨hR, normal, hcurv, htube⟩ := h
  refine ⟨hr, normal, hcurv.mono hrR, htube.mono ?_⟩
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  exact ⟨hx, lt_of_le_of_lt (neg_le_neg hrR) ht.1, ht.2.trans_le hrR⟩

variable (F) (i : Fin d)

/-- The two actual hemisphere neighborhoods intersect exactly in the
equator neighborhood. Equator reach is not needed for this identity. -/
theorem thickening_lowerPatch_inter_upperPatch (h : F.IsTameBoundary R)
    {a : ℝ} (haR : a ≤ R) :
    thickening a (F.lowerPatch i) ∩ thickening a (F.upperPatch i) =
      thickening a (F.equator i) := by
  obtain ⟨hR, normal, hcurv, htube⟩ := h
  exact F.toImmersedRegion.thickening_boundaryPatch_inter_eq normal htube haR
    (F.isCompact_lowerPatch i) (F.isCompact_upperPatch i)
    (coordinateEquator_subset_lowerHemisphere i) (coordinateEquator_subset_upperHemisphere i)
    (lowerHemisphere_diff_interior_subset_equator i)
    (upperHemisphere_diff_interior_subset_equator i)
    (le_of_eq (lowerHemisphere_inter_upperHemisphere i))

theorem configuration_E_eq_equator (h : F.IsTameBoundary R) {a : ℝ} (haR : a ≤ R) :
    (F.configuration i a).E = thickening a (F.equator i) :=
  F.thickening_lowerPatch_inter_upperPatch i h haR

/-- The lower hemisphere has reach at least `R`, derived from the actual
embedded tube and equator reach. -/
theorem lowerPatch_hasReach (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) :
    HasReach (F.lowerPatch i) R := by
  obtain ⟨hR, normal, hcurv, htube⟩ := h
  intro z hz
  exact F.toImmersedRegion.existsUnique_nearest_subset_of_mem_thickening normal hR htube
    (lowerHemisphere i) (coordinateEquator i) (F.isCompact_lowerPatch i)
    (coordinateEquator_subset_lowerHemisphere i)
    (lowerHemisphere_diff_interior_subset_equator i) hΓ hz

/-- The upper hemisphere has the same derived reach. -/
theorem upperPatch_hasReach (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) :
    HasReach (F.upperPatch i) R := by
  obtain ⟨hR, normal, hcurv, htube⟩ := h
  intro z hz
  exact F.toImmersedRegion.existsUnique_nearest_subset_of_mem_thickening normal hR htube
    (upperHemisphere i) (coordinateEquator i) (F.isCompact_upperPatch i)
    (coordinateEquator_subset_upperHemisphere i)
    (upperHemisphere_diff_interior_subset_equator i) hΓ hz

theorem lowerPatch_infDist_sq_contDiffOn
    (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) :
    ContDiffOn ℝ 1 (fun z : Ambient d => infDist z (F.lowerPatch i)^2)
      (thickening R (F.lowerPatch i)) :=
  NearestPoint.contDiffOn_one_infDist_sq (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i h hΓ)

theorem upperPatch_infDist_sq_contDiffOn
    (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) :
    ContDiffOn ℝ 1 (fun z : Ambient d => infDist z (F.upperPatch i)^2)
      (thickening R (F.upperPatch i)) :=
  NearestPoint.contDiffOn_one_infDist_sq (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i h hΓ)

/-- The actual lower distance-level collar, whose inverse reads the
nearest point and signed distance. -/
def lowerPatch_levelTubeHomeomorph (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) :
    ({x : Ambient d // infDist x (F.lowerPatch i)=w} × Ioo (-w) (R-w)) ≃ₜ
      {z : Ambient d // 0 < infDist z (F.lowerPatch i) ∧ z ∈ thickening R (F.lowerPatch i)} :=
  NearestPoint.levelTubeHomeomorph (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i h hΓ) hw hwR

def upperPatch_levelTubeHomeomorph (h : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) :
    ({x : Ambient d // infDist x (F.upperPatch i)=w} × Ioo (-w) (R-w)) ≃ₜ
      {z : Ambient d // 0 < infDist z (F.upperPatch i) ∧ z ∈ thickening R (F.upperPatch i)} :=
  NearestPoint.levelTubeHomeomorph (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i h hΓ) hw hwR

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.IsTameBoundary.mono,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_E_eq_equator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_infDist_sq_contDiffOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_infDist_sq_contDiffOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_levelTubeHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_levelTubeHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
