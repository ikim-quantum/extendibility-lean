import ExtendibilityPaper.Geometry.NearestPointRay
import ExtendibilityPaper.Geometry.NearestPointProximalAlgebra
import ExtendibilityPaper.Geometry.NearestPointLipschitz

/-! Quantitative metric consequences of genuine reach. The normal-ray and
proximal inequalities are derived from uniqueness of nearest points, rather
than included as extra hypotheses in the reach assumption. -/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- The proximal quadratic inequality follows from unique nearest points
throughout the radius-R tube. Its normal-ray premise is proved internally. -/
theorem proximal_inequality_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0<R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist z q=infDist z S)
    {x p q : E} (hx : x ∈ thickening R S) (hp : p ∈ S)
    (hxp : dist x p=infDist x S) (hq : q ∈ S) :
    inner ℝ (x-p) (q-p) ≤ (dist x p/(2*R))*‖q-p‖^2 := by
  by_cases hzero : dist x p=0
  · have hxp' : x=p := dist_eq_zero.mp hzero
    simp [hxp']
  · have hd : 0<dist x p := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
    let d := dist x p
    let u := d⁻¹ • (x-p)
    have hd0 : 0<d := hd
    have hu : ‖u‖=1 := by
      simp only [u,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)]
      rw [← dist_eq_norm,inv_mul_cancel₀ hd0.ne']
    have heq : p+d • u=x := by
      dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ hd0.ne',one_smul]
      abel
    have hdR : d<R := by
      rw [show d=infDist x S from hxp]
      exact (mem_thickening_iff_infDist_lt ⟨p,hp⟩).mp hx
    have hstart : infDist (p+d • u) S=d := by rw [heq]; exact hxp.symm
    have hRay := infDist_unit_ray hS R hreach hp hu hd0 hdR hstart
    have hbound := inner_le_of_ray_infDist hR hu hRay hq
    have hm := mul_le_mul_of_nonneg_left hbound hd0.le
    dsimp only [u] at hm
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hd0.ne',one_mul] at hm
    convert hm using 1
    ring

/-- Any two actual nearest points satisfy the quantitative projection
estimate on a smaller tube. All proximal inequalities are derived from reach. -/
theorem dist_nearest_le_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0<R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist z q=infDist z S)
    {r : ℝ} (hrR : r<R) {x y p q : E} (hp : p ∈ S) (hq : q ∈ S)
    (hxp : dist x p=infDist x S) (hyq : dist y q=infDist y S)
    (hdx : dist x p ≤ r) (hdy : dist y q ≤ r) :
    dist p q ≤ (R/(R-r))*dist x y := by
  have hx : x ∈ thickening R S := mem_thickening_iff.mpr ⟨p,hp,hdx.trans_lt hrR⟩
  have hy : y ∈ thickening R S := mem_thickening_iff.mpr ⟨q,hq,hdy.trans_lt hrR⟩
  apply dist_le_of_proximal_inequalities hR hrR hdx hdy
  · simpa only [norm_sub_rev q p] using proximal_inequality_of_reach hS R hR hreach hx hp hxp hq
  · exact proximal_inequality_of_reach hS R hR hreach hy hq hyq hp

/-- The canonical projection is Lipschitz on every smaller open tube, with
the explicit reach constant. This is derived from nearest-point uniqueness. -/
theorem lipschitzOnWith_extension_of_reach (hS : IsCompact S) (R : ℝ) (hR : 0<R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist z q=infDist z S)
    {r : ℝ} (hrR : r<R) :
    LipschitzOnWith ⟨R/(R-r),div_nonneg hR.le (sub_pos.mpr hrR).le⟩
      (extension hS R) (thickening r S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxR := thickening_mono hrR.le S hx
  have hyR := thickening_mono hrR.le S hy
  rw [extension_of_mem hS hxR,extension_of_mem hS hyR]
  have hp := (map hS R ⟨x,hxR⟩).property
  have hq := (map hS R ⟨y,hyR⟩).property
  have hxp := map_dist hS R ⟨x,hxR⟩
  have hyq := map_dist hS R ⟨y,hyR⟩
  exact dist_nearest_le_of_reach hS R hR hreach hrR hp hq hxp hyq
    (hxp.trans_le ((mem_thickening_iff_infDist_lt ⟨_,hp⟩).mp hx).le)
    (hyq.trans_le ((mem_thickening_iff_infDist_lt ⟨_,hq⟩).mp hy).le)

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.proximal_inequality_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.dist_nearest_le_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_extension_of_reach] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
