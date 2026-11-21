import ExtendibilityPaper.Geometry.SmoothDistanceAmbientHomeomorph

/-!
# Smoothing an interior hole relative to its exterior

The actual ambient smoothing map is supported in the twice-radius metric
neighborhood. Every containing outer region is preserved. Restriction gives
an actual homeomorphism of the closed exterior regions, fixing every point
outside that neighborhood, including any buffered outer collar.
-/

noncomputable section
open Set Metric MeasureTheory

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}
variable (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
  (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

include hne

theorem smoothDistanceAmbientHomeomorph_eq_self_outside {z : E}
    (hz : z ∉ thickening (2*w) S) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z = z := by
  apply smoothDistanceAmbientHomeomorph_eq_self hS R hreach hw hwR ρ hρ hρw
  have hd : 2*w ≤ infDist z S := by
    exact le_of_not_gt (fun h => hz ((mem_thickening_iff_infDist_lt hne).mpr h))
  rw [abs_of_nonneg (by linarith : 0 ≤ infDist z S-w)]
  linarith

/-- Any chosen outer set containing the support neighborhood is preserved
pointwise in membership; no regularity of that outer set is needed. -/
theorem smoothDistanceAmbientHomeomorph_mem_outer_iff {X : Set E}
    (hcover : thickening (2*w) S ⊆ X) (z : E) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z ∈ X ↔ z ∈ X := by
  let H := smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw
  have hfix (x : E) (hx : x ∉ X) : H x = x :=
    smoothDistanceAmbientHomeomorph_eq_self_outside hS hne R hreach hw hwR ρ hρ hρw
      (fun hh => hx (hcover hh))
  constructor
  · intro hz
    by_contra hn
    change H z ∈ X at hz
    rw [hfix z hn] at hz
    exact hn hz
  · intro hz
    by_contra hn
    have he : H z = z := H.injective (hfix (H z) hn)
    exact hn (he.symm ▸ hz)

theorem smoothDistanceAmbientHomeomorph_image_outer {X : Set E}
    (hcover : thickening (2*w) S ⊆ X) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' X = X := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (smoothDistanceAmbientHomeomorph_mem_outer_iff hS hne R hreach hw hwR ρ hρ hρw
      hcover x).mpr hx
  · intro hz
    let H := smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (smoothDistanceAmbientHomeomorph_mem_outer_iff hS hne R hreach hw hwR ρ hρ hρw
      hcover (H.symm z)).mp
    change H (H.symm z) ∈ X
    rw [H.apply_symm_apply]
    exact hz

theorem smoothDistanceAmbientHomeomorph_image_exterior {X : Set E}
    (hcover : thickening (2*w) S ⊆ X) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' (X \ thickening w S) =
      X \ interior (smoothDistanceSublevel S w ρ hρ) := by
  rw [image_sdiff (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw).injective,
    smoothDistanceAmbientHomeomorph_image_outer hS hne R hreach hw hwR ρ hρ hρw hcover,
    smoothDistanceAmbientHomeomorph_image_thickening_interior hS R hreach hw hwR ρ hρ hρw hne]

/-- The closed exterior retains the boundary of the hole. The underlying
map is the actual compactly supported ambient smoothing motion. -/
def smoothDistanceExteriorHomeomorph {X : Set E} (hcover : thickening (2*w) S ⊆ X) :
    ↥(X \ thickening w S) ≃ₜ ↥(X \ interior (smoothDistanceSublevel S w ρ hρ)) :=
  ((smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw).image _).trans
    (Homeomorph.setCongr (smoothDistanceAmbientHomeomorph_image_exterior
      hS hne R hreach hw hwR ρ hρ hρw hcover))

@[simp] theorem smoothDistanceExteriorHomeomorph_apply {X : Set E}
    (hcover : thickening (2*w) S ⊆ X) (x : ↥(X \ thickening w S)) :
    (smoothDistanceExteriorHomeomorph hS hne R hreach hw hwR ρ hρ hρw hcover x).val =
      smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw x.val := rfl

theorem smoothDistanceExteriorHomeomorph_fixed {X : Set E}
    (hcover : thickening (2*w) S ⊆ X) (x : ↥(X \ thickening w S))
    (hx : x.val ∉ thickening (2*w) S) :
    (smoothDistanceExteriorHomeomorph hS hne R hreach hw hwR ρ hρ hρw hcover x).val = x.val :=
  smoothDistanceAmbientHomeomorph_eq_self_outside hS hne R hreach hw hwR ρ hρ hρw hx

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothDistanceAmbientHomeomorph_eq_self_outside,
      ``ExtendibilityPaper.Geometry.smoothDistanceAmbientHomeomorph_mem_outer_iff,
      ``ExtendibilityPaper.Geometry.smoothDistanceAmbientHomeomorph_image_outer,
      ``ExtendibilityPaper.Geometry.smoothDistanceAmbientHomeomorph_image_exterior,
      ``ExtendibilityPaper.Geometry.smoothDistanceExteriorHomeomorph,
      ``ExtendibilityPaper.Geometry.smoothDistanceExteriorHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.smoothDistanceExteriorHomeomorph_fixed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
