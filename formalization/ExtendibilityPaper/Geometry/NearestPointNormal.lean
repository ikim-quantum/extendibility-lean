import ExtendibilityPaper.Geometry.NearestPointReach
import ExtendibilityPaper.Geometry.NearestPointResidual
import ExtendibilityPaper.Geometry.NearestPointLevel

/-!
# Quantitative unit normals to distance levels inside reach

Reach supplies the proximal inequalities for actual nearest points. They
make the residual map nonexpansive on the closed half-radius tube. On each
positive distance level this gives a unit normal with Lipschitz constant
the reciprocal of the level radius. No higher smoothness is asserted.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- The actual normalized nearest-point displacement on a distance level.
Its totalization away from the reach tube is only for convenience. -/
def levelNormal (hS : IsCompact S) (R w : ℝ) (x : E) : E :=
  w⁻¹ • (x - extension hS R x)

/-- On a positive distance level below the tube radius, the normalized
residual has norm one, independently of nearest-point uniqueness. -/
theorem norm_levelNormal (hS : IsCompact S) (R : ℝ)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w) :
    ‖levelNormal hS R w x‖ = 1 := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, infDist_empty] at hx
      linarith
    · exact hne
  have hxR : x ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR)
  rw [levelNormal, extension_of_mem hS hxR, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le), ← dist_eq_norm,
    map_dist hS R ⟨x,hxR⟩, hx,
    inv_mul_cancel₀ hw.ne']

/-- This unit normal is the actual derivative direction of the distance
function on its regular positive level. -/
theorem hasFDerivAt_infDist_levelNormal (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w) :
    HasFDerivAt (fun z : E => infDist z S) (innerSL ℝ (levelNormal hS R w x)) x := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, infDist_empty] at hx
      linarith
    · exact hne
  have hxR : x ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR)
  have hd := hasFDerivAt_infDist hS R hreach hxR (hw.trans_eq hx.symm)
  convert hd using 1
  ext v
  simp [levelNormal, extension_of_mem hS hxR, hx]

variable [ProperSpace E]

/-- Actual nearest-point residuals are nonexpansive whenever both points
are within half the reach radius of the compact set. -/
theorem residual_norm_le_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x y p q : E} (hp : p ∈ S) (hq : q ∈ S)
    (hxp : dist x p = infDist x S) (hyq : dist y q = infDist y S)
    (hdx : dist x p ≤ R / 2) (hdy : dist y q ≤ R / 2) :
    ‖(x - p) - (y - q)‖ ≤ ‖x - y‖ := by
  have hx : x ∈ thickening R S :=
    mem_thickening_iff.mpr ⟨p, hp, hdx.trans_lt (by linarith)⟩
  have hy : y ∈ thickening R S :=
    mem_thickening_iff.mpr ⟨q, hq, hdy.trans_lt (by linarith)⟩
  apply residual_norm_le_of_half_radius hR
    (by simpa only [dist_eq_norm] using hdx) (by simpa only [dist_eq_norm] using hdy)
  · simpa only [dist_eq_norm, norm_sub_rev q p] using
      proximal_inequality_of_reach hS R hR hreach hx hp hxp hq
  · simpa only [dist_eq_norm] using
      proximal_inequality_of_reach hS R hR hreach hy hq hyq hp

/-- The same bound for the actual canonical nearest-point extension. -/
theorem residual_extension_norm_le_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x y : E} (hx : x ∈ thickening R S) (hy : y ∈ thickening R S)
    (hdx : infDist x S ≤ R / 2) (hdy : infDist y S ≤ R / 2) :
    ‖(x - extension hS R x) - (y - extension hS R y)‖ ≤ ‖x - y‖ := by
  rw [extension_of_mem hS hx, extension_of_mem hS hy]
  exact residual_norm_le_of_reach hS R hR hreach
    (map hS R ⟨x,hx⟩).property (map hS R ⟨y,hy⟩).property
    (map_dist hS R ⟨x,hx⟩) (map_dist hS R ⟨y,hy⟩)
    ((map_dist hS R ⟨x,hx⟩).trans_le hdx)
    ((map_dist hS R ⟨y,hy⟩).trans_le hdy)

/-- The residual map is one-Lipschitz on the closed half-radius tube,
including its outer level and allowing the compact set to be empty. -/
theorem lipschitzOnWith_residual_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S) :
    LipschitzOnWith 1 (fun x : E => x - extension hS R x) (cthickening (R / 2) S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hsub := cthickening_subset_thickening' hR (by linarith : R / 2 < R) S
  have hhalf {z : E} (hz : z ∈ cthickening (R / 2) S) : infDist z S ≤ R / 2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hz)
    simpa only [infDist, ENNReal.toReal_ofReal (by positivity : 0 ≤ R / 2)] using hh
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    residual_extension_norm_le_of_reach hS R hR hreach (hsub hx) (hsub hy) (hhalf hx) (hhalf hy)

/-- On a positive level at most half the reach radius, the actual unit
normal has Lipschitz constant `1 / w`. -/
theorem lipschitzOnWith_levelNormal (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R / 2) :
    LipschitzOnWith ⟨w⁻¹, inv_nonneg.mpr hw.le⟩
      (levelNormal hS R w) {x : E | infDist x S = w} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [mem_ofPred_eq, he, infDist_empty] at hx
      linarith
    · exact hne
  have hwR' : w < R := hwR.trans_lt (by linarith)
  have hxR : x ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR')
  have hyR : y ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hy.trans_lt hwR')
  have hb := residual_extension_norm_le_of_reach hS R hR hreach hxR hyR
    (hx.trans_le hwR) (hy.trans_le hwR)
  change dist (w⁻¹ • (x - extension hS R x)) (w⁻¹ • (y - extension hS R y)) ≤
    w⁻¹ * dist x y
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
    dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hw.le)

/-- The metric-tube frontier carries the same proved unit normal and
reciprocal-radius Lipschitz bound. -/
theorem levelNormal_frontier_bounds (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R / 2) :
    (∀ x ∈ frontier (thickening w S), ‖levelNormal hS R w x‖ = 1) ∧
      LipschitzOnWith ⟨w⁻¹, inv_nonneg.mpr hw.le⟩
        (levelNormal hS R w) (frontier (thickening w S)) := by
  rw [frontier_thickening_eq_infDist_level S hw]
  exact ⟨fun _ hx => norm_levelNormal hS R hw (hwR.trans_lt (by linarith)) hx,
    lipschitzOnWith_levelNormal hS R hR hreach hw hwR⟩

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.levelNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_levelNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.hasFDerivAt_infDist_levelNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.residual_norm_le_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.residual_extension_norm_le_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_residual_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_levelNormal,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelNormal_frontier_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
