import ExtendibilityPaper.Geometry.MicroRecipeSphere

/-! Injectivity of the actual glued sphere forces the two open disk
images to be disjoint. The proof uses the canonical two hemisphere lifts;
it does not assume graph ordering, graph coordinates, or a degree theorem. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E : Type*} [NormedAddCommGroup E]
variable {F : Type*}

/-- Gluing two disk parametrizations on the standard Euclidean unit sphere.
The lower branch is chosen on the equator; matching rim values make this
choice immaterial. -/
def gluedDiskSphereMap (lower upper : E → F) (p : UnitSphere E) : F :=
  if p.val.snd ≤ 0 then lower p.val.fst else upper p.val.fst

theorem lowerSpherePoint_snd_neg (x : E) (hx : ‖x‖ < 1) :
    (lowerSpherePoint x hx.le).val.snd < 0 := by
  change -Real.sqrt (1 - ‖x‖ ^ 2) < 0
  exact neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg x]))

theorem upperSpherePoint_snd_pos (x : E) (hx : ‖x‖ < 1) :
    0 < (upperSpherePoint x hx.le).val.snd := by
  change 0 < Real.sqrt (1 - ‖x‖ ^ 2)
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg x])

@[simp] theorem gluedDiskSphereMap_lowerSpherePoint (lower upper : E → F)
    (x : E) (hx : ‖x‖ ≤ 1) :
    gluedDiskSphereMap lower upper (lowerSpherePoint x hx) = lower x := by
  exact ite_eq_left (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem gluedDiskSphereMap_upperSpherePoint_interior (lower upper : E → F)
    (x : E) (hx : ‖x‖ < 1) :
    gluedDiskSphereMap lower upper (upperSpherePoint x hx.le) = upper x := by
  exact ite_eq_right (upperSpherePoint_snd_pos x hx).not_ge

theorem gluedDiskSphereMap_upperSpherePoint (lower upper : E → F)
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x)
    (x : E) (hx : ‖x‖ ≤ 1) :
    gluedDiskSphereMap lower upper (upperSpherePoint x hx) = upper x := by
  rcases lt_or_eq_of_le hx with hi | he
  · exact gluedDiskSphereMap_upperSpherePoint_interior lower upper x hi
  · change (if Real.sqrt (1 - ‖x‖ ^ 2) ≤ 0 then lower x else upper x) = upper x
    rw [hboundary x he]
    simp

/-- The two open disk images are genuinely disjoint whenever they are the
two hemisphere parametrizations of the SAME injective sphere map. -/
theorem disjoint_openDiskImages_of_injective_sphere
    (s : UnitSphere E → F) (hinj : Function.Injective s) (lower upper : E → F)
    (hl : ∀ x (hx : ‖x‖ < 1), s (lowerSpherePoint x hx.le) = lower x)
    (hu : ∀ x (hx : ‖x‖ < 1), s (upperSpherePoint x hx.le) = upper x) :
    Disjoint (lower '' ball (0 : E) 1) (upper '' ball (0 : E) 1) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, hxl⟩ ⟨y, hy, hyu⟩
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have he : lowerSpherePoint x hx'.le = upperSpherePoint y hy'.le :=
    hinj ((hl x hx').trans (hxl.trans (hyu.symm.trans (hu y hy').symm)))
  have he' := congrArg (fun p : UnitSphere E => p.val.snd) he
  have hneg := lowerSpherePoint_snd_neg x hx'
  have hpos := upperSpherePoint_snd_pos y hy'
  linarith

/-- Specialization to the literal standard gluing, ready for the raw
microscopic hemisphere maps before constructing any graph heights. -/
theorem disjoint_openDiskImages_of_gluedDiskSphereMap_injective
    (lower upper : E → F) (hinj : Function.Injective (gluedDiskSphereMap lower upper)) :
    Disjoint (lower '' ball (0 : E) 1) (upper '' ball (0 : E) 1) :=
  disjoint_openDiskImages_of_injective_sphere (gluedDiskSphereMap lower upper) hinj lower upper
    (fun x hx => gluedDiskSphereMap_lowerSpherePoint lower upper x hx.le)
    (fun x hx => gluedDiskSphereMap_upperSpherePoint_interior lower upper x hx)

variable [TopologicalSpace F]

/-- Matching continuous disk parametrizations glue continuously on the
actual sphere. Only continuity on the closed disks is required. -/
theorem continuous_gluedDiskSphereMap (lower upper : E → F)
    (hl : ContinuousOn lower (closedBall (0 : E) 1))
    (hu : ContinuousOn upper (closedBall (0 : E) 1))
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x) :
    Continuous (gluedDiskSphereMap lower upper) := by
  have hfst : Continuous (fun p : UnitSphere E => p.val.fst) :=
    (WithLp.continuous_fst 2 E ℝ).comp continuous_subtype_val
  have hmem (p : UnitSphere E) : p.val.fst ∈ closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.mpr (sphere_fst_norm_le p)
  have hsnd : Continuous (fun p : UnitSphere E => p.val.snd) :=
    (WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val
  apply (hl.comp_continuous hfst hmem).if_le (hu.comp_continuous hfst hmem) hsnd continuous_const
  intro p hp
  exact hboundary _ ((sphere_fst_norm_eq_one_iff p).mpr hp)

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.disjoint_openDiskImages_of_injective_sphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.disjoint_openDiskImages_of_gluedDiskSphereMap_injective,
      ``ExtendibilityPaper.Geometry.MicroRecipe.continuous_gluedDiskSphereMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
