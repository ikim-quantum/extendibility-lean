import ExtendibilityPaper.Geometry.HasReachIsometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Reach under positive ambient similarities

Positive scalar multiplication scales both nearest-point distances and the
reach radius. Translation and a linear isometry equivalence then give the
literal ambient similarity `x ↦ c + k • L x`. No compactness, nonemptiness,
or positivity of the initial reach radius is required.
-/

noncomputable section
open Set Metric
open scoped Pointwise

namespace ExtendibilityPaper.Geometry.HasReach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Set E} {R k : ℝ}

/-- Positive homotheties scale the actual nearest-point reach radius. -/
theorem smul (h : HasReach S R) (hk : 0 < k) :
    HasReach ((fun x => k • x) '' S) (k * R) := by
  have hd (x y : E) : dist (k • x) (k • y) = k * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg hk.le]
  have hi (x : E) : infDist (k • x) ((fun y => k • y) '' S) =
      k * infDist x S := by
    change infDist (k • x) (k • S) = _
    rw [infDist_smul₀ hk.ne', Real.norm_of_nonneg hk.le]
  intro z hz
  let x := k⁻¹ • z
  have hxz : k • x = z := smul_inv_smul₀ hk.ne' z
  rw [← hxz] at hz ⊢
  have hx : x ∈ thickening R S := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hdist⟩ := mem_thickening_iff.mp hz
    rw [hd] at hdist
    exact mem_thickening_iff.mpr ⟨v, hv, (mul_lt_mul_iff_right₀ hk).mp hdist⟩
  obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h x hx
  refine ⟨k • y, ⟨⟨y, hy, rfl⟩, ?_⟩, ?_⟩
  · rw [hd, hi, hxy]
  · rintro _ ⟨⟨v, hv, rfl⟩, hvdist⟩
    rw [hd, hi] at hvdist
    exact congrArg (fun w => k • w) (hu v ⟨hv, mul_left_cancel₀ hk.ne' hvdist⟩)

/-- The exact homothety equivalence, including empty sets and nonpositive radii. -/
theorem smul_iff (hk : 0 < k) :
    HasReach ((fun x => k • x) '' S) (k * R) ↔ HasReach S R := by
  constructor
  · intro h
    have hh := h.smul (inv_pos.mpr hk)
    have himage : (fun x => k⁻¹ • x) '' ((fun x => k • x) '' S) = S := by
      rw [Set.image_image]
      simp only [inv_smul_smul₀ hk.ne', Set.image_id']
    rw [himage, inv_mul_cancel_left₀ hk.ne'] at hh
    exact hh
  · exact fun h => h.smul hk

/-- Reach scales under the literal positive similarity used for the ambient
disk construction. -/
theorem similarity (h : HasReach S R) (hk : 0 < k) (c : F)
    (L : E ≃ₗᵢ[ℝ] F) :
    HasReach ((fun x => c + k • L x) '' S) (k * R) := by
  have hh := ((h.isometryEquiv L.toIsometryEquiv).smul hk).isometryEquiv
    (IsometryEquiv.addLeft c)
  simpa only [Set.image_image, Function.comp_def, IsometryEquiv.addLeft_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv] using hh

/-- A positive ambient similarity gives an exact equivalence of reach bounds. -/
theorem similarity_iff (hk : 0 < k) (c : F) (L : E ≃ₗᵢ[ℝ] F) :
    HasReach ((fun x => c + k • L x) '' S) (k * R) ↔ HasReach S R := by
  have himage : (fun x => c + k • L x) '' S =
      (IsometryEquiv.addLeft c) '' ((fun y => k • y) '' (L '' S)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himage, isometryEquiv_iff, smul_iff hk]
  exact isometryEquiv_iff L.toIsometryEquiv

end ExtendibilityPaper.Geometry.HasReach

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.HasReach.smul,
      ``ExtendibilityPaper.Geometry.HasReach.smul_iff,
      ``ExtendibilityPaper.Geometry.HasReach.similarity,
      ``ExtendibilityPaper.Geometry.HasReach.similarity_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
