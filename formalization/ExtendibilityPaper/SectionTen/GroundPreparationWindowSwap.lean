import ExtendibilityPaper.Geometry.HalfLipschitzPair
import ExtendibilityPaper.Geometry.GluedDiskSphere

/-! Exchange of the two hemispheres of a standard pair.

The conditions defining the paired family are symmetric in the two sheets,
so the pair with its sheets exchanged is again in the family. Its discarded
side `Ba_a(f_+(D))` is the input side `Ba_a(f_-(D))` of the original pair,
and both pairs have the same support. Thus a condition imposed on the upper
thickened hemisphere of every pair is the same condition on the lower one. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe

/-- Reflection of the unit sphere across its equator. -/
def sphereReflection {E : Type*} [NormedAddCommGroup E] (p : UnitSphere E) : UnitSphere E :=
  ⟨WithLp.toLp 2 (p.val.fst, -p.val.snd), by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (p.val.fst, -p.val.snd))
    change ‖WithLp.toLp 2 (p.val.fst, -p.val.snd)‖ ^ 2 =
      ‖p.val.fst‖ ^ 2 + ‖-p.val.snd‖ ^ 2 at hsq
    rw [norm_neg, Real.norm_eq_abs, sq_abs, sphere_norm_sq p] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (p.val.fst, -p.val.snd))]⟩

theorem sphereReflection_involutive {E : Type*} [NormedAddCommGroup E] :
    Function.Involutive (sphereReflection (E := E)) := by
  intro p
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext rfl (neg_neg p.val.snd)

/-- Exchanging the sheets precomposes the glued sphere with the reflection. -/
theorem gluedDiskSphereMap_swap {E F : Type*} [NormedAddCommGroup E] (lower upper : E → F)
    (hrim : ∀ x, ‖x‖ = 1 → lower x = upper x) (p : UnitSphere E) :
    gluedDiskSphereMap upper lower p = gluedDiskSphereMap lower upper (sphereReflection p) := by
  change (if p.val.snd ≤ 0 then upper p.val.fst else lower p.val.fst) =
    (if -p.val.snd ≤ 0 then lower p.val.fst else upper p.val.fst)
  rcases lt_trichotomy p.val.snd 0 with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
  · rw [ite_eq_left h.le, ite_eq_left (by linarith)]
    exact (hrim _ ((sphere_fst_norm_eq_one_iff p).mpr h)).symm
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]

namespace HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

/-- The same embedded sphere with the roles of the two hemispheres exchanged. -/
def swap : HalfLipschitzPair n R where
  lower := p.upper
  upper := p.lower
  horizontal := p.horizontal
  radius_pos := p.radius_pos
  lower_nearflat := p.upper_nearflat
  upper_nearflat := p.lower_nearflat
  rim := p.rim.symm
  sphere_injective := by
    have hrim : ∀ x : Ambient n, ‖x‖ = 1 → p.lower x = p.upper x := fun x hx =>
      p.rim (mem_sphere_zero_iff_norm.mpr hx)
    have he : gluedDiskSphereMap p.upper p.lower =
        gluedDiskSphereMap p.lower p.upper ∘ sphereReflection :=
      funext (gluedDiskSphereMap_swap p.lower p.upper hrim)
    rw [he]
    exact p.sphere_injective.comp sphereReflection_involutive.injective

@[simp] theorem swap_lowerSheet : p.swap.lowerSheet = p.upperSheet := rfl
@[simp] theorem swap_upperSheet : p.swap.upperSheet = p.lowerSheet := rfl

theorem swap_boundary : p.swap.boundary = p.boundary := union_comm _ _

theorem swap_interior : p.swap.interior = p.interior := by
  unfold interior
  rw [swap_boundary]

/-- The discarded side of the exchanged pair is the input of the original. -/
theorem swap_discardedSide (a : ℝ) :
    (p.swap.configuration a).discardedSide = (p.configuration a).input := by
  rw [configuration, configuration, Configuration.fromRegions_discardedSide,
    Configuration.fromRegions_input, swap_upperSheet]

theorem swap_support (a : ℝ) :
    (p.swap.configuration a).support = (p.configuration a).support := by
  rw [configuration, configuration, Configuration.fromRegions_support,
    Configuration.fromRegions_support, swap_interior, swap_lowerSheet, swap_upperSheet,
    union_assoc, union_assoc, union_comm (thickening a p.upperSheet)]

end HalfLipschitzPair
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.swap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.swap_discardedSide,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.swap_support] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
