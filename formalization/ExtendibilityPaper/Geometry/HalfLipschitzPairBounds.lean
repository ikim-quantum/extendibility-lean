import ExtendibilityPaper.Geometry.HalfLipschitzPair
import Mathlib.Topology.Connected.Basic

/-! # Radius bounds for the actual paired hemispheres

Both sheets lie in the same radius R/2 ball about any chosen rim point.
Every bounded complementary component lies there as well: a point outside
the ball has an unbounded radial ray in its complementary component. This
uses the actual intrinsic interior and does not require graph coordinates.
-/
noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry

/-- A bounded complementary component cannot escape a closed ball that
contains the removed set. The outward ray supplies the obstruction. -/
theorem boundedComplementaryComponent_mem_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c x : E} {b : ℝ} (hb : 0≤b)
    (hS : S⊆closedBall c b)
    (hx : Bornology.IsBounded (connectedComponentIn Sᶜ x)) :
    x∈closedBall c b := by
  by_contra hxb
  have hdx : b<‖x-c‖ := by
    simpa only [mem_closedBall,dist_eq_norm,not_le] using hxb
  have hd : 0<‖x-c‖ := lt_of_le_of_lt hb hdx
  let ray : ℝ → E := fun t => c+t • (x-c)
  have hdist (t : ℝ) (ht : 1≤t) : dist (ray t) c=t*‖x-c‖ := by
    simp only [ray,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
  have hsub : ray '' Ici (1:ℝ)⊆Sᶜ := by
    rintro _ ⟨t,ht,rfl⟩ hmem
    change 1≤t at ht
    have hball := hS hmem
    rw [mem_closedBall,hdist t ht] at hball
    have hle : ‖x-c‖≤t*‖x-c‖ := by nlinarith
    linarith
  have hpre : IsPreconnected (ray '' Ici (1:ℝ)) :=
    isPreconnected_Ici.image ray
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
  have hstart : x∈ray '' Ici (1:ℝ) := by
    refine ⟨1,(show (1:ℝ)≤1 from le_rfl),?_⟩
    simp [ray]
  have hbounded := hx.subset (hpre.subset_connectedComponentIn hstart hsub)
  obtain ⟨M,hM⟩ := hbounded.subset_closedBall c
  let t := max 1 (M/‖x-c‖+1)
  have ht : 1≤t := le_max_left _ _
  have hMt := hM (show ray t∈ray '' Ici (1:ℝ) from ⟨t,ht,rfl⟩)
  rw [mem_closedBall,hdist t ht] at hMt
  have hlarge : M/‖x-c‖<t := (lt_add_one _).trans_le (le_max_right _ _)
  exact (not_lt_of_ge hMt) ((div_lt_iff₀ hd).mp hlarge)

namespace MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)
variable (x₀ : Ambient n) (hx₀ : ‖x₀‖=1)
include hx₀

/-- The literal lower sheet lies in radius R/2 about the chosen rim point. -/
theorem lowerSheet_subset_closedBall : p.lowerSheet⊆closedBall (p.lower x₀) (R/2) := by
  have h := image_disk_subset_closedBall_of_normalizedSheetDeviation p.scale_pos
    p.lower p.horizontal p.lower_nearflat x₀ hx₀
  have hrad : 3*p.scale=R/2 := by unfold scale; ring
  simpa only [lowerSheet,hrad] using h

/-- Rim agreement puts the upper sheet in the same ball as the lower sheet. -/
theorem upperSheet_subset_closedBall : p.upperSheet⊆closedBall (p.lower x₀) (R/2) := by
  have hrim : p.lower x₀=p.upper x₀ := p.rim (by simpa using hx₀)
  rw [hrim]
  have h := image_disk_subset_closedBall_of_normalizedSheetDeviation p.scale_pos
    p.upper p.horizontal p.upper_nearflat x₀ hx₀
  have hrad : 3*p.scale=R/2 := by unfold scale; ring
  simpa only [upperSheet,hrad] using h

theorem boundary_subset_closedBall : p.boundary⊆closedBall (p.lower x₀) (R/2) :=
  union_subset (p.lowerSheet_subset_closedBall x₀ hx₀) (p.upperSheet_subset_closedBall x₀ hx₀)

/-- The actual bounded-component interior has the same radius bound. -/
theorem interior_subset_closedBall : p.interior⊆closedBall (p.lower x₀) (R/2) := by
  intro x hx
  exact boundedComplementaryComponent_mem_closedBall (div_nonneg p.radius_pos.le (by norm_num))
    (p.boundary_subset_closedBall x₀ hx₀) hx.2

/-- Thickness greater than R/2 covers the entire actual interior from
the single common rim point, so the configuration has empty core. -/
theorem configuration_C_eq_empty {a : ℝ} (ha : R/2<a) :
    (p.configuration a).C=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hdist := p.interior_subset_closedBall x₀ hx₀ hx.1
  have hthick : x∈thickening a p.lowerSheet := by
    apply mem_thickening_iff.mpr
    refine ⟨p.lower x₀,⟨x₀,?_,rfl⟩,lt_of_le_of_lt hdist ha⟩
    simpa only [mem_closedBall,dist_zero_right,hx₀] using (le_refl (1:ℝ))
  exact hx.2 (Or.inl hthick)

end MicroRecipe.HalfLipschitzPair
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.boundedComplementaryComponent_mem_closedBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.lowerSheet_subset_closedBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.upperSheet_subset_closedBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.boundary_subset_closedBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_subset_closedBall,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_C_eq_empty] do
    unless (←getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
