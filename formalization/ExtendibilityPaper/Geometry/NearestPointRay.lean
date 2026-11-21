import ExtendibilityPaper.Geometry.NearestPointRayLocal
import ExtendibilityPaper.Geometry.RayContinuation

/-! A nearest normal ray remains minimizing throughout the reach radius.
Backward segments supply one direction; actual local outward prolongation
and connectedness supply the other. No global normal-ray property is assumed.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- Once a unit ray from a point of the compact set realizes positive
distance below reach, it realizes distance at every smaller or larger
positive parameter below that same reach. -/
theorem infDist_unit_ray (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E,y ∈ S ∧ dist x y=infDist x S)
    {p u : E} (hp : p ∈ S) (hu : ‖u‖=1)
    {d : ℝ} (hd0 : 0<d) (hdR : d<R) (hstart : infDist (p+d • u) S=d) :
    ∀ s ∈ Ioo 0 R,infDist (p+s • u) S=s := by
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (p+t • u) p=t := by
    simp [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hu]
  apply eq_on_positive_interval_of_backward_and_local_forward
    (fun t : ℝ => infDist (p+t • u) S)
  · exact ((continuous_infDist_pt S).comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  · exact ⟨d,⟨hd0,hdR⟩,hstart⟩
  · intro t ht hgood s hs hst
    have hyd : dist (p+t • u) p=infDist (p+t • u) S :=
      (hdist t ht.1.le).trans hgood.symm
    have hc0 : 0 ≤ s/t := div_nonneg hs.1.le ht.1.le
    have hc1 : s/t ≤ 1 := (div_le_one ht.1).mpr hst
    have heq : p+(s/t) • ((p+t • u)-p)=p+s • u := by
      simp only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.1.ne']
    have hm := infDist_segment_of_eq hp hyd hc0 hc1
    rw [heq,hdist t ht.1.le,div_mul_cancel₀ _ ht.1.ne'] at hm
    exact hm
  · intro t ht hgood
    refine ⟨(R-t)/4,by linarith [ht.2],?_⟩
    intro s hs hts hsmall
    rcases hts.eq_or_lt with heq | hlt
    · simpa only [← heq] using hgood
    · have hyd : dist (p+t • u) p=infDist (p+t • u) S :=
        (hdist t ht.1.le).trans hgood.symm
      have hm := infDist_local_outward_ray hS R hreach hp hyd
        (ht.1.trans_eq hgood.symm) (sub_pos.mpr hlt)
        (show s-t<(R-infDist (p+t • u) S)/4 by rw [hgood]; linarith)
      rw [hgood] at hm
      have heq : (p+t • u)+((s-t)/t) • ((p+t • u)-p)=p+s • u := by
        simp only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.1.ne']
        module
      rw [heq] at hm
      convert hm using 1
      ring

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.NearestPoint.infDist_unit_ray do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in full normal-ray prolongation"
