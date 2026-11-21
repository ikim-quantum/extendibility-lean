import ExtendibilityPaper.Geometry.SmoothSublevelManifold

/-!
# An actual smooth ball with an interior smooth hole

A literal product defining function describes the outer closed ball minus
the open hole. Its two zero-level components are disjoint and regular.
The previously constructed sublevel atlas therefore gives the actual
manifold with boundary and immersed region, without an annulus claim.
-/

noncomputable section
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal defining function, negative on the region between the two boundaries. -/
def definingFunction (g : E → ℝ) (w : ℝ) (c : E) (L : ℝ) (z : E) : ℝ :=
  (g z-w)*(‖z-c‖^2-L^2)

omit [InnerProductSpace ℝ E] in
/-- The product defining function describes exactly the intended holed ball. -/
theorem sublevel_eq {g : E → ℝ} {w L : ℝ} {c : E} (hL : 0 < L)
    (hhole : {z | g z ≤ w} ⊆ ball c L) :
    {z | definingFunction g w c L z ≤ 0} = closedBall c L \ {z | g z < w} := by
  ext z
  change (g z-w)*(‖z-c‖^2-L^2) ≤ 0 ↔ dist z c ≤ L ∧ ¬g z < w
  rw [dist_eq_norm]
  by_cases hball : ‖z-c‖ ≤ L
  · by_cases hgw : w ≤ g z
    · have hq : ‖z-c‖^2-L^2 ≤ 0 := by nlinarith [norm_nonneg (z-c)]
      exact iff_of_true (mul_nonpos_of_nonneg_of_nonpos (by linarith) hq) ⟨hball,not_lt.mpr hgw⟩
    · have hgz : g z < w := lt_of_not_ge hgw
      have hz : ‖z-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole hgz.le
      have hq : ‖z-c‖^2-L^2 < 0 := by nlinarith [norm_nonneg (z-c)]
      have hp : 0 < (g z-w)*(‖z-c‖^2-L^2) := mul_pos_of_neg_of_neg (by linarith) hq
      constructor
      · intro h
        linarith
      · intro h
        exact (h.2 hgz).elim
  · have hnorm : L < ‖z-c‖ := lt_of_not_ge hball
    have hgw : w < g z := by
      by_contra hg
      have hz : ‖z-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole (le_of_not_gt hg)
      linarith
    have hq : 0 < ‖z-c‖^2-L^2 := by nlinarith
    have hp : 0 < (g z-w)*(‖z-c‖^2-L^2) := mul_pos (by linarith) hq
    constructor
    · intro h
      linarith
    · intro h
      exact (hball h.1).elim

omit [InnerProductSpace ℝ E] in
/-- The zero level consists of the literal inner level and the outer sphere. -/
theorem zero_level_eq {g : E → ℝ} {w L : ℝ} {c : E} (hL : 0 < L) :
    {z | definingFunction g w c L z = 0} = {z | g z = w} ∪ sphere c L := by
  ext z
  change (g z-w)*(‖z-c‖^2-L^2) = 0 ↔ g z = w ∨ dist z c = L
  rw [mul_eq_zero,sub_eq_zero,dist_eq_norm]
  have hq : ‖z-c‖^2-L^2 = 0 ↔ ‖z-c‖ = L := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (z-c)]
  rw [hq]

omit [InnerProductSpace ℝ E] in
/-- The hole containment makes the two actual boundary components disjoint. -/
theorem disjoint_boundary_components {g : E → ℝ} {w L : ℝ} {c : E}
    (hhole : {z | g z ≤ w} ⊆ ball c L) :
    Disjoint {z | g z = w} (sphere c L) := by
  apply Set.disjoint_left.mpr
  intro z hz hs
  have hb := hhole (show g z ≤ w from hz.le)
  exact (ne_of_lt hb) hs

/-- The product has the same global smoothness as the hole defining function. -/
theorem contDiff_definingFunction {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (w : ℝ) (c : E) (L : ℝ) :
    ContDiff ℝ ∞ (definingFunction g w c L) :=
  (hg.sub contDiff_const).mul (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)

/-- The actual derivative of the product defining function. -/
theorem fderiv_definingFunction {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (w : ℝ) (c : E) (L : ℝ) (z : E) :
    fderiv ℝ (definingFunction g w c L) z =
      (g z-w) • ((2 : ℝ) • innerSL ℝ (z-c)) + (‖z-c‖^2-L^2) • fderiv ℝ g z := by
  have hq : HasFDerivAt (fun y : E => ‖y-c‖^2-L^2) ((2 : ℝ) • innerSL ℝ (z-c)) z := by
    have hh := ((hasStrictFDerivAt_norm_sq (z-c)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)).sub_const (L^2)
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq,two_smul] using hh
  exact (((hg.differentiable (by simp) z).hasFDerivAt.sub_const w).mul hq).fderiv

/-- On the inner boundary the derivative is a nonzero negative multiple of
the original hole derivative. -/
theorem norm_fderiv_pos_inner {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c z : E} (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hz : g z = w) (hreg : 0 < ‖fderiv ℝ g z‖) :
    0 < ‖fderiv ℝ (definingFunction g w c L) z‖ := by
  have hb : ‖z-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole hz.le
  have hq : ‖z-c‖^2-L^2 < 0 := by nlinarith [norm_nonneg (z-c)]
  rw [fderiv_definingFunction hg,hz,sub_self,zero_smul,zero_add,norm_smul]
  exact mul_pos (norm_pos_iff.mpr hq.ne) hreg

/-- On the outer sphere the derivative is a positive multiple of the
nonzero radial derivative. -/
theorem norm_fderiv_pos_outer {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c z : E} (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hz : z ∈ sphere c L) : 0 < ‖fderiv ℝ (definingFunction g w c L) z‖ := by
  have hnorm : ‖z-c‖ = L := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hgw : w < g z := by
    by_contra hg
    have hb : dist z c < L := hhole (le_of_not_gt hg)
    rw [show dist z c = L from hz] at hb
    exact (lt_irrefl L hb).elim
  rw [fderiv_definingFunction hg,hnorm,sub_self,zero_smul,add_zero,
    norm_smul,norm_smul,innerSL_apply_norm,hnorm]
  norm_num only [Real.norm_ofNat]
  exact mul_pos (norm_pos_iff.mpr (sub_pos.mpr hgw).ne') (by positivity)

/-- Every point of the product zero level is regular, as proved separately
on its two disjoint physical components. -/
theorem norm_fderiv_pos_zero {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c : E} (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hreg : ∀ z : {z : E | g z = w}, 0 < ‖fderiv ℝ g z.val‖)
    (z : {z : E | definingFunction g w c L z = 0}) :
    0 < ‖fderiv ℝ (definingFunction g w c L) z.val‖ := by
  have hz : z.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact z.property
  rcases hz with hz | hz
  · exact norm_fderiv_pos_inner hg hL hhole hz (hreg ⟨z.val,hz⟩)
  · exact norm_fderiv_pos_outer hg hL hhole hz

section Euclidean

variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L : ℝ} {c : Ambient d}

/-- The actual source and boundary are the scalar sublevel and zero level;
`sublevel_eq` and `zero_level_eq` identify their literal geometric sets. -/
abbrev Source (g : Ambient d → ℝ) (w : ℝ) (c : Ambient d) (L : ℝ) :=
  {z : Ambient d | definingFunction g w c L z ≤ 0}
abbrev Boundary (g : Ambient d → ℝ) (w : ℝ) (c : Ambient d) (L : ℝ) :=
  {z : Ambient d | definingFunction g w c L z = 0}

variable (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)

@[instance_reducible] def sourceChartedSpace : ChartedSpace (EuclideanHalfSpace d) (Source g w c L) :=
  SmoothSublevel.sublevelChartedSpace (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)

@[instance_reducible] def boundaryChartedSpace : ChartedSpace (Ambient (d-1)) (Boundary g w c L) :=
  SmoothLevel.levelChartedSpace (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)

theorem source_isManifold :
    letI := sourceChartedSpace hg hL hhole hreg
    IsManifold (𝓡∂ d) ∞ (Source g w c L) :=
  SmoothSublevel.sublevel_isManifold (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)

omit [NeZero d] in
theorem boundary_isManifold :
    letI := boundaryChartedSpace hg hL hhole hreg
    IsManifold (𝓡 (d-1)) ∞ (Boundary g w c L) :=
  SmoothLevel.level_isManifold (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)

/-- The actual smooth holed-ball region, under the literal ambient inclusion. -/
def immersedRegion :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ImmersedRegion d (Source g w c L) (Boundary g w c L) :=
  SmoothSublevel.immersedRegion (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)

include hg hL hhole in
omit [NeZero d] in
theorem isCompact_source : IsCompact {z : Ambient d | definingFunction g w c L z ≤ 0} := by
  apply (isCompact_closedBall c L).of_isClosed_subset
    (isClosed_le (contDiff_definingFunction hg w c L).continuous continuous_const)
  rw [sublevel_eq hL hhole]
  exact sdiff_subset

end Euclidean
end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.sublevel_eq,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.zero_level_eq,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.disjoint_boundary_components,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.contDiff_definingFunction,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.fderiv_definingFunction,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.norm_fderiv_pos_zero,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.source_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.boundary_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isCompact_source] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in actual smooth holed ball"
