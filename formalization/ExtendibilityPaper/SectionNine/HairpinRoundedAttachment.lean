import ExtendibilityPaper.Geometry.SmoothMaximum

/-! Smooth rounding of the union of an annular half-space and a solid
cylindrical handle in attachment coordinates. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def roundedFace (η w : ℝ) (z : E × ℝ) : ℝ :=
  smoothMaximum η (-z.2) (w^2-‖z.1‖^2)

theorem roundedFace_smooth (η w : ℝ) : ContDiff ℝ ∞ (roundedFace (E:=E) η w) :=
  (smoothMaximum_contDiff η).comp (contDiff_snd.neg.prodMk (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)))

omit [InnerProductSpace ℝ E] in
theorem roundedFace_contains {w η : ℝ} (hη : 0<η) (z : E × ℝ) (h : z.2≤0 ∨ ‖z.1‖^2≤w^2) :
    0≤roundedFace η w z := by
  apply le_trans _ (max_le_smoothMaximum hη _ _)
  rcases h with h|h
  · exact (neg_nonneg.mpr h).trans (le_max_left _ _)
  · exact (sub_nonneg.mpr h).trans (le_max_right _ _)

omit [InnerProductSpace ℝ E] in
theorem roundedFace_outer {w η : ℝ} (hη : 0<η) (z : E × ℝ) (h : 0≤roundedFace η w z) :
    z.2≤η/2 ∨ ‖z.1‖^2≤w^2+η/2 := by
  have hh := h.trans (smoothMaximum_le_max_add hη _ _)
  rcases le_total (-z.2) (w^2-‖z.1‖^2) with a|a
  · rw [max_eq_right a] at hh; exact Or.inr (by linarith)
  · rw [max_eq_left a] at hh; exact Or.inl (by linarith)

omit [InnerProductSpace ℝ E] in
/-- Beyond two smoothing widths the outgoing solid is the exact original
cylinder, including the boundary. -/
theorem roundedFace_cylindrical {w η : ℝ} (hη : 0<η) (z : E × ℝ) (ht : 2*η≤z.2) :
    0≤roundedFace η w z ↔ ‖z.1‖^2≤w^2 := by
  refine ⟨fun h => ?_,fun h => roundedFace_contains hη _ (Or.inr h)⟩
  obtain h'|h' := roundedFace_outer hη _ h
  · linarith
  rw [roundedFace,smoothMaximum_eq_right hη (by linarith : η≤(w^2-‖z.1‖^2)-(-z.2))] at h
  linarith

omit [InnerProductSpace ℝ E] in
theorem roundedFace_planar {w η : ℝ} (hη : 0<η) (z : E × ℝ) (hv : w^2+2*η≤‖z.1‖^2) :
    0≤roundedFace η w z ↔ z.2≤0 := by
  refine ⟨fun h => ?_,fun h => roundedFace_contains hη _ (Or.inl h)⟩
  obtain h'|h' := roundedFace_outer hη _ h
  · rw [roundedFace,smoothMaximum_eq_left hη (by linarith : η≤ -z.2-(w^2-‖z.1‖^2))] at h
    linarith
  · linarith

/-- The level is regular throughout the rounded transition, including
the places where a derivative weight of the smoothed maximum vanishes. -/
theorem roundedFace_regular {w η : ℝ} (hη : 0<η) (hw : 0<w) (z : E × ℝ)
    (hz : roundedFace η w z=0) : fderiv ℝ (roundedFace η w) z≠0 := by
  have bound := (le_max_right (-z.2) (w^2-‖z.1‖^2)).trans (max_le_smoothMaximum hη _ _)
  change _≤roundedFace η w z at bound
  rw [hz] at bound
  have hp : 0 < ‖z.1‖^2 := by nlinarith [sq_pos_of_pos hw]
  let g := fun p : E × ℝ => (-p.2,w^2-‖p.1‖^2)
  let f := fun q : ℝ × ℝ => smoothMaximum η q.1 q.2
  have hd := ((smoothMaximum_hasFDerivAt η (g z)).comp z
    ((hasFDerivAt_snd (𝕜:=ℝ) (E:=E) (F:=ℝ)).neg.prodMk ((hasFDerivAt_const (w^2) z).sub ((hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z hasFDerivAt_fst))))
  let v : E × ℝ := (z.1,2*‖z.1‖^2)
  have derivval : fderiv ℝ (roundedFace η w) z v= -(2*‖z.1‖^2) := by
    change fderiv ℝ (f ∘ g) z v=_
    rw [hd.fderiv,ContinuousLinearMap.comp_apply]
    rw [←(smoothMaximum_hasFDerivAt η (g z)).fderiv,smoothMaximum_fderiv_apply]
    have hsum := (smoothMaximum_weights hη (g z).1 (g z).2).2.2.2.2
    simp [v]
    nlinarith [congrArg (fun u : ℝ => u*(2*‖z.1‖^2)) hsum]
  intro he
  rw [he] at derivval
  simpa using (show (0:ℝ)≠ -(2*‖z.1‖^2) by linarith) (by simpa using derivval)

end ExtendibilityPaper.SectionNine.HairpinJoin
