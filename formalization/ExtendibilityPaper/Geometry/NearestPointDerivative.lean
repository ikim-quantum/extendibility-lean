import ExtendibilityPaper.Geometry.NearestPointContinuity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative of squared distance to a compact set with reach

Only uniqueness and continuity of nearest points are used. The projection
itself need not be differentiable: the two nearest-point comparisons give
a first-order expansion with an error controlled by its continuity.
-/

noncomputable section
open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- A totalization used solely to state ambient derivatives. Inside the
thickening it is the actual nearest-point map. -/
def extension (hS : IsCompact S) (R : ℝ) (x : E) : E := by
  classical
  exact if hx : x ∈ thickening R S then (map hS R ⟨x,hx⟩).val else x

omit [InnerProductSpace ℝ E] in
theorem extension_of_mem (hS : IsCompact S) {R : ℝ} {x : E}
    (hx : x ∈ thickening R S) :
    extension hS R x = (map hS R ⟨x,hx⟩).val := by
  simp only [extension,dite_eq_left hx]

omit [InnerProductSpace ℝ E] in
theorem continuousOn_extension (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    ContinuousOn (extension hS R) (thickening R S) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_coe_map_of_existsUnique hS R hreach using 1
  funext x
  exact extension_of_mem hS x.property

/-- Both nearest-point inequalities control the complete Taylor remainder. -/
theorem sq_distance_error_le (hS : IsCompact S) {R : ℝ} {x y : E}
    (hx : x ∈ thickening R S) (hy : y ∈ thickening R S) :
    |infDist y S ^ 2 - infDist x S ^ 2 -
        2 * ⟪x - extension hS R x,y-x⟫_ℝ| ≤
      (‖y-x‖ + 2 * ‖extension hS R y-extension hS R x‖) * ‖y-x‖ := by
  let px := extension hS R x
  let py := extension hS R y
  have hpx : px ∈ S := by
    dsimp only [px]
    rw [extension_of_mem hS hx]
    exact (map hS R ⟨x,hx⟩).property
  have hpy : py ∈ S := by
    dsimp only [py]
    rw [extension_of_mem hS hy]
    exact (map hS R ⟨y,hy⟩).property
  have hxd : infDist x S = ‖x-px‖ := by
    dsimp only [px]
    rw [extension_of_mem hS hx]
    simpa only [dist_eq_norm] using (map_dist hS R ⟨x,hx⟩).symm
  have hyd : infDist y S = ‖y-py‖ := by
    dsimp only [py]
    rw [extension_of_mem hS hy]
    simpa only [dist_eq_norm] using (map_dist hS R ⟨y,hy⟩).symm
  have hxmin : ‖x-px‖ ^ 2 ≤ ‖x-py‖ ^ 2 := by
    have h := infDist_le_dist_of_mem (x:=x) hpy
    rw [hxd,dist_eq_norm] at h
    nlinarith [norm_nonneg (x-px),norm_nonneg (x-py)]
  have hymin : ‖y-py‖ ^ 2 ≤ ‖y-px‖ ^ 2 := by
    have h := infDist_le_dist_of_mem (x:=y) hpx
    rw [hyd,dist_eq_norm] at h
    nlinarith [norm_nonneg (y-py),norm_nonneg (y-px)]
  have hexp (p : E) : ‖y-p‖ ^ 2 =
      ‖x-p‖ ^ 2 + 2 * ⟪x-p,y-x⟫_ℝ + ‖y-x‖ ^ 2 := by
    convert norm_add_sq_real (x-p) (y-x) using 1
    congr 1
    abel_nf
  have hinner : ⟪x-py,y-x⟫_ℝ = ⟪x-px,y-x⟫_ℝ + ⟪px-py,y-x⟫_ℝ := by
    rw [← inner_add_left]
    congr 1
    abel
  have hinnerbound := (abs_le.mp (abs_real_inner_le_norm (px-py) (y-x))).1
  rw [norm_sub_rev px py] at hinnerbound
  rw [hxd,hyd]
  change |‖y-py‖ ^ 2 - ‖x-px‖ ^ 2 - 2 * ⟪x-px,y-x⟫_ℝ| ≤
    (‖y-x‖ + 2 * ‖py-px‖) * ‖y-x‖
  have hyexp := hexp py
  have hxexp := hexp px
  rw [hinner] at hyexp
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ‖y-x‖,
    mul_nonneg (norm_nonneg (py-px)) (norm_nonneg (y-x))]

/-- Squared distance is differentiable throughout the open reach neighborhood.
The derivative is twice the inner product with the displacement from the
unique nearest point. No derivative of the nearest-point map is assumed. -/
theorem hasFDerivAt_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) :
    HasFDerivAt (fun z : E => infDist z S ^ 2)
      ((2 : ℝ) • innerSL ℝ (x-(map hS R ⟨x,hx⟩).val)) x := by
  rw [← extension_of_mem hS hx]
  have hp : ContinuousAt (extension hS R) x :=
    (continuousOn_extension hS R hreach x hx).continuousAt (isOpen_thickening.mem_nhds hx)
  have ht : Tendsto (fun y : E => ‖y-x‖ + 2 * ‖extension hS R y-extension hS R x‖)
      (𝓝 x) (𝓝 0) := by
    have hh : ContinuousAt
        (fun y : E => ‖y-x‖ + 2 * ‖extension hS R y-extension hS R x‖) x :=
      (continuousAt_id.sub continuousAt_const).norm.add
        ((hp.sub continuousAt_const).norm.const_mul 2)
    simpa using hh.tendsto
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [isOpen_thickening.mem_nhds hx,ht.eventually (gt_mem_nhds hε)] with y hy he
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul,Real.norm_eq_abs]
  exact (sq_distance_error_le hS hx hy).trans
    (mul_le_mul_of_nonneg_right he.le (norm_nonneg (y-x)))

theorem differentiableOn_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    DifferentiableOn ℝ (fun z : E => infDist z S ^ 2) (thickening R S) :=
  fun _ hx => (hasFDerivAt_infDist_sq hS R hreach hx).differentiableAt.differentiableWithinAt

theorem fderiv_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) :
    fderiv ℝ (fun z : E => infDist z S ^ 2) x =
      (2 : ℝ) • innerSL ℝ (x-(map hS R ⟨x,hx⟩).val) :=
  (hasFDerivAt_infDist_sq hS R hreach hx).fderiv

/-- The derivative varies continuously, though the projection need not have
a derivative. Thus squared distance has precisely the claimed C¹ regularity. -/
theorem continuousOn_fderiv_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    ContinuousOn (fderiv ℝ (fun z : E => infDist z S ^ 2)) (thickening R S) := by
  have hh : ContinuousOn
      (fun x : E => (2 : ℝ) • innerSL ℝ (x-extension hS R x)) (thickening R S) :=
    ((innerSL ℝ).continuous.comp_continuousOn
      (continuousOn_id.sub (continuousOn_extension hS R hreach))).const_smul (2 : ℝ)
  apply hh.congr
  intro x hx
  simpa only [extension_of_mem hS hx] using fderiv_infDist_sq hS R hreach hx

theorem contDiffOn_one_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    ContDiffOn ℝ 1 (fun z : E => infDist z S ^ 2) (thickening R S) := by
  rw [show (1 : ℕ∞ω) = 0+1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_thickening]
  exact ⟨differentiableOn_infDist_sq hS R hreach,by simp,
    contDiffOn_zero.mpr (continuousOn_fderiv_infDist_sq hS R hreach)⟩

/-- Quantitative nondegeneracy of every positive-distance level. -/
theorem norm_fderiv_infDist_sq (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) :
    ‖fderiv ℝ (fun z : E => infDist z S ^ 2) x‖ = 2 * infDist x S := by
  rw [fderiv_infDist_sq hS R hreach hx,norm_smul,innerSL_apply_norm]
  rw [show ‖(2 : ℝ)‖ = 2 by norm_num]
  congr 1
  exact (dist_eq_norm _ _).symm.trans (map_dist hS R ⟨x,hx⟩)

/-- No critical points occur on positive-distance levels inside the reach
neighborhood. This is an actual derivative statement, not an assumed tube chart. -/
theorem fderiv_infDist_sq_ne_zero (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) (hd : 0 < infDist x S) :
    fderiv ℝ (fun z : E => infDist z S ^ 2) x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_fderiv_infDist_sq hS R hreach hx]
  positivity

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.continuousOn_extension,
      ``ExtendibilityPaper.Geometry.NearestPoint.sq_distance_error_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.hasFDerivAt_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.differentiableOn_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuousOn_fderiv_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.contDiffOn_one_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_fderiv_infDist_sq,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_sq_ne_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
