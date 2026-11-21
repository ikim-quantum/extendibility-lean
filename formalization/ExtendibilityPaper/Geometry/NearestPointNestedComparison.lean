import ExtendibilityPaper.Geometry.NearestPointAnnulus

/-!
# Comparing actual distance normals of nested sets

Reach of the larger set controls the difference of the two nearest feet by
the gap between the two distance functions. Normalizing the actual residuals
then gives a quantitative comparison of distance normals. Reach of the
smaller set is needed only to identify its normal with the distance derivative.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact normalization identity, retaining both residual lengths. -/
theorem norm_normalized_sub_sq_mul {v w : E} (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ^ 2 * (‖v‖ * ‖w‖) =
      ‖v-w‖ ^ 2 - (‖v‖-‖w‖) ^ 2 := by
  have hvn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),inv_mul_cancel₀ hv.ne']
  have hwn : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_cancel₀ hw.ne']
  rw [norm_sub_sq_real,norm_sub_sq_real,hvn,hwn,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

variable [ProperSpace E] {S T : Set E}

/-- Comparing an actual nearest foot on a set of reach R with any other
point of that set gives a sharpened squared-distance comparison. -/
theorem nearest_chord_sq_le (hT : IsCompact T) {R : ℝ} (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    {z p q : E} (hp : p ∈ T) (hq : q ∈ T)
    (hpmin : dist z p = infDist z T) (hz : dist z p < R) :
    (1-dist z p/R) * ‖q-p‖ ^ 2 ≤ dist z q ^ 2 - dist z p ^ 2 := by
  have hprox := proximal_inequality_of_reach hT R hR hreach
    (mem_thickening_iff.mpr ⟨p,hp,hz⟩) hp hpmin hq
  have hexp : dist z q ^ 2 = dist z p ^ 2 + ‖q-p‖ ^ 2 -
      2*⟪z-p,q-p⟫_ℝ := by
    rw [dist_eq_norm,dist_eq_norm,show z-q = (z-p)-(q-p) by abel,
      norm_sub_sq_real]
    ring
  have hc : 2*(dist z p/(2*R)) = dist z p/R := by ring
  nlinarith

/-- The nearest-foot comparison for nested sets. Only the larger set
needs reach; the feet are genuine distance minimizers. -/
theorem nested_nearest_sq_le (hT : IsCompact T) {R : ℝ} (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {z pS pT : E} (hpS : pS ∈ S) (hpT : pT ∈ T)
    (hminS : dist z pS = infDist z S) (hminT : dist z pT = infDist z T)
    (hz : infDist z T < R) :
    (1-infDist z T/R) * ‖pS-pT‖ ^ 2 ≤ infDist z S ^ 2 - infDist z T ^ 2 := by
  simpa only [hminS,hminT] using nearest_chord_sq_le hT hR hreach hpT (hST hpS)
    hminT (hminT.trans_lt hz)

/-- On the closed half-radius tube, the quadratic normal discrepancy is
controlled by four times the relative distance gap. -/
theorem normalized_nearest_nested_sq_le (hT : IsCompact T) {R : ℝ} (hR : 0 < R)
    (hreach : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {z pS pT : E} (hpS : pS ∈ S) (hpT : pT ∈ T)
    (hminS : dist z pS = infDist z S) (hminT : dist z pT = infDist z T)
    (hdT : 0 < infDist z T) (hdS : infDist z S ≤ R/2) :
    ‖(infDist z S)⁻¹ • (z-pS) - (infDist z T)⁻¹ • (z-pT)‖ ^ 2 ≤
      4*(infDist z S-infDist z T)/infDist z T := by
  have horder : infDist z T ≤ infDist z S := by
    rw [← hminS]
    exact infDist_le_dist_of_mem (hST hpS)
  have hdS0 := hdT.trans_le horder
  have hdTR : infDist z T < R := by linarith
  have hfoot := nested_nearest_sq_le hT hR hreach hST hpS hpT hminS hminT hdTR
  have hhalf : (1/2 : ℝ) ≤ 1-infDist z T/R := by
    have hdiv : infDist z T/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
    linarith
  have hfoot2 : ‖pS-pT‖ ^ 2 ≤ 2*(infDist z S ^ 2-infDist z T ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖pS-pT‖)
    linarith
  have hnormS : ‖z-pS‖ = infDist z S := by simpa only [dist_eq_norm] using hminS
  have hnormT : ‖z-pT‖ = infDist z T := by simpa only [dist_eq_norm] using hminT
  have heq := norm_normalized_sub_sq_mul
    (hdS0.trans_eq hnormS.symm) (hdT.trans_eq hnormT.symm)
  rw [hnormS,hnormT,show (z-pS)-(z-pT) = -(pS-pT) by abel,norm_neg] at heq
  apply (le_div_iff₀ hdT).mpr
  have hmul :
      (‖(infDist z S)⁻¹ • (z-pS) - (infDist z T)⁻¹ • (z-pT)‖ ^ 2 * infDist z T) *
        infDist z S ≤ (4*(infDist z S-infDist z T)) * infDist z S := by
    nlinarith [sq_nonneg (infDist z S-infDist z T)]
  exact (mul_le_mul_iff_left₀ hdS0).mp (by simpa only [mul_comm] using hmul)

/-- The comparison for the actual canonical distance normals. Positivity
of the smaller-set distance is supplied by the displayed distance ordering,
so neither set needs an additional nonemptiness hypothesis. -/
theorem distanceNormal_nested_sq_le (hS : IsCompact S) (hT : IsCompact T)
    {R : ℝ} (hR : 0 < R)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {z : E} (hdT : 0 < infDist z T)
    (horder : infDist z T ≤ infDist z S) (hdS : infDist z S ≤ R/2) :
    ‖distanceNormal hS R z-distanceNormal hT R z‖ ^ 2 ≤
      4*(infDist z S-infDist z T)/infDist z T := by
  have hneS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he,infDist_empty] at horder
      linarith
    · exact hne
  have hxS : z ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hneS).mpr (by linarith)
  have hxT : z ∈ thickening R T :=
    (mem_thickening_iff_infDist_lt (hneS.mono hST)).mpr (by linarith)
  rw [distanceNormal,distanceNormal,extension_of_mem hS hxS,extension_of_mem hT hxT]
  exact normalized_nearest_nested_sq_le hT hR hreachT hST
    (map hS R ⟨z,hxS⟩).property (map hT R ⟨z,hxT⟩).property
    (map_dist hS R ⟨z,hxS⟩) (map_dist hT R ⟨z,hxT⟩) hdT hdS

/-- A directly usable small-gap criterion for closeness of the actual
unit residual normals; no differentiability of either projection is assumed. -/
theorem distanceNormal_nested_norm_le (hS : IsCompact S) (hT : IsCompact T)
    {R : ℝ} (hR : 0 < R)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {z : E} (hdT : 0 < infDist z T)
    (horder : infDist z T ≤ infDist z S) (hdS : infDist z S ≤ R/2)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : infDist z S-infDist z T ≤ ε^2*infDist z T/4) :
    ‖distanceNormal hS R z-distanceNormal hT R z‖ ≤ ε := by
  have hsq := distanceNormal_nested_sq_le hS hT hR hreachT hST hdT horder hdS
  have hb : 4*(infDist z S-infDist z T)/infDist z T ≤ ε^2 := by
    apply (div_le_iff₀ hdT).mpr
    linarith
  have hh := hsq.trans hb
  nlinarith [norm_nonneg (distanceNormal hS R z-distanceNormal hT R z)]

/-- When both nested compact sets have reach, this is an estimate for the
actual Fréchet derivatives of their distance functions at the same point. -/
theorem fderiv_infDist_nested_sq_le (hS : IsCompact S) (hT : IsCompact T)
    {R : ℝ} (hR : 0 < R)
    (hreachS : ∀ x ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist x q = infDist x S)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {z : E} (hdT : 0 < infDist z T)
    (horder : infDist z T ≤ infDist z S) (hdS : infDist z S ≤ R/2) :
    ‖fderiv ℝ (fun x => infDist x S) z-fderiv ℝ (fun x => infDist x T) z‖ ^ 2 ≤
      4*(infDist z S-infDist z T)/infDist z T := by
  have hneS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he,infDist_empty] at horder
      linarith
    · exact hne
  have hxS : z ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hneS).mpr (by linarith)
  have hxT : z ∈ thickening R T :=
    (mem_thickening_iff_infDist_lt (hneS.mono hST)).mpr (by linarith)
  rw [fderiv_infDist_eq_inner_distanceNormal hS R hreachS hxS (hdT.trans_le horder),
    fderiv_infDist_eq_inner_distanceNormal hT R hreachT hxT hdT,
    ← map_sub,innerSL_apply_norm]
  exact distanceNormal_nested_sq_le hS hT hR hreachT hST hdT horder hdS

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_normalized_sub_sq_mul,
      ``ExtendibilityPaper.Geometry.NearestPoint.nearest_chord_sq_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.nested_nearest_sq_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.normalized_nearest_nested_sq_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.distanceNormal_nested_sq_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.distanceNormal_nested_norm_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_nested_sq_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
