import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic for smooth replacement at larger scales

The target thickness may first be reduced to meet a quantitative smoothing
budget at the actual normalization `targetRadius / 6`. The threshold below
is chosen from the dimension constants alone, before the target radii or a
ratio parameter. In particular, it does not replace the target hypothesis
`C * r₁ ≤ targetThickness` by a stronger lower bound on the target ratio.

These are scalar inequalities only. Smooth replacement, configuration
monotonicity and the geometric good-triple construction are separate inputs
to any later extendibility theorem.
-/

noncomputable section
namespace ExtendibilityPaper.Geometry.SmoothReplacementScales

/-- The thickness used for smoothing, before configuration monotonicity. -/
def reducedThickness (cap targetThickness targetRadius : ℝ) : ℝ :=
  min targetThickness (cap * targetRadius)

/-- The fraction of target thickness retained when it is at most one sixth
of the target radius. -/
def retention (cap : ℝ) : ℝ := min 1 (6 * cap)

/-- Include both a direct lower bound and the manuscript scale `r₂ = r₁ / c₂`. -/
def demand (A c₂ : ℝ) : ℝ := max A (A / c₂)

/-- This also covers smooth-region constants smaller than one. -/
def expansion (S : ℝ) : ℝ := max 1 S

/-- A threshold independent of all target radii and of the eventual ratio. -/
def threshold (A S csm c₂ cap : ℝ) : ℝ :=
  expansion S * demand A c₂ / (csm * retention cap)

/-- A cap with strict slack for a prescribed normalized smoothing budget. -/
def smoothingCap (budget : ℝ) : ℝ := min (1 / 6) (budget / 12)

theorem retention_pos {cap : ℝ} (hcap : 0 < cap) : 0 < retention cap := by
  unfold retention
  positivity

theorem demand_pos {A c₂ : ℝ} (hA : 0 < A) : 0 < demand A c₂ :=
  hA.trans_le (le_max_left _ _)

theorem threshold_pos {A S csm c₂ cap : ℝ}
    (hA : 0 < A) (hcsm : 0 < csm) (hcap : 0 < cap) :
    0 < threshold A S csm c₂ cap := by
  exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (demand_pos hA)) (mul_pos hcsm (retention_pos hcap))

/-- Clipping retains a fixed positive fraction of the original target
thickness, without requiring the original ratio to satisfy the smoothing cap. -/
theorem reducedThickness_bounds {cap thickness radius : ℝ}
    (hcap : 0 < cap) (ht : 0 < thickness) (hthin : thickness ≤ radius / 6) :
    0 < reducedThickness cap thickness radius ∧
      reducedThickness cap thickness radius ≤ thickness ∧
      reducedThickness cap thickness radius ≤ cap * radius ∧
      retention cap * thickness ≤ reducedThickness cap thickness radius := by
  have hR : 0 < radius := by linarith
  have hr₁ : retention cap ≤ 1 := min_le_left _ _
  have hr₂ : retention cap ≤ 6 * cap := min_le_right _ _
  refine ⟨lt_min ht (mul_pos hcap hR), min_le_left _ _, min_le_right _ _, ?_⟩
  apply le_min
  · nlinarith
  · have := mul_le_mul_of_nonneg_left hthin hcap.le
    have := mul_le_mul_of_nonneg_right hr₂ ht.le
    nlinarith

/-- Normalize by the actual horizontal scale of the micro recipe, `radius / 6`. -/
theorem reducedThickness_normalized_le {cap thickness radius : ℝ}
    (hR : 0 < radius) :
    reducedThickness cap thickness radius / (radius / 6) ≤ 6 * cap := by
  apply (div_le_iff₀ (by positivity : 0 < radius / 6)).2
  have := min_le_right thickness (cap * radius)
  change min thickness (cap * radius) ≤ _
  nlinarith

/-- The explicit cap gives half of the supplied normalized budget and is
itself no larger than the admissible target ratio one sixth. -/
theorem smoothingCap_spec {budget : ℝ} (hb : 0 < budget) :
    0 < smoothingCap budget ∧ smoothingCap budget ≤ 1 / 6 ∧
      6 * smoothingCap budget ≤ budget / 2 := by
  refine ⟨by unfold smoothingCap; positivity, min_le_left _ _, ?_⟩
  have := min_le_right (1 / 6 : ℝ) (budget / 12)
  change 6 * min (1 / 6) (budget / 12) ≤ _
  linarith

theorem reducedThickness_normalized_lt {budget thickness radius : ℝ}
    (hb : 0 < budget) (hR : 0 < radius) :
    reducedThickness (smoothingCap budget) thickness radius / (radius / 6) < budget := by
  have h₁ := reducedThickness_normalized_le
    (cap := smoothingCap budget) (thickness := thickness) hR
  have h₂ := (smoothingCap_spec hb).2.2
  linarith

/-- The dimension-only threshold leaves enough room for the large smooth
region theorem and for every allowed replacement thickness. The chosen
`a = demand A c₂ * r₁` also meets the manuscript lower bound `A * (r₁ / c₂)`. -/
theorem replacement_room {A S csm c₂ cap r₁ thickness radius : ℝ}
    (hA : 0 < A) (hcsm : 0 < csm) (hcap : 0 < cap) (hr₁ : 0 < r₁)
    (hlarge : threshold A S csm c₂ cap * r₁ ≤ thickness)
    (hthin : thickness ≤ radius / 6) :
    0 < thickness ∧ 0 < radius ∧
      0 < reducedThickness cap thickness radius ∧
      0 < demand A c₂ * r₁ ∧
      A * r₁ ≤ demand A c₂ * r₁ ∧
      A * (r₁ / c₂) ≤ demand A c₂ * r₁ ∧
      demand A c₂ * r₁ ≤ csm * reducedThickness cap thickness radius ∧
      S * (demand A c₂ * r₁) ≤ csm * reducedThickness cap thickness radius := by
  have ht : 0 < thickness :=
    (mul_pos (threshold_pos hA hcsm hcap) hr₁).trans_le hlarge
  have hR : 0 < radius := by linarith
  have hret := retention_pos hcap
  have hbounds := reducedThickness_bounds hcap ht hthin
  have hc : csm * retention cap * threshold A S csm c₂ cap =
      expansion S * demand A c₂ := by
    unfold threshold
    field_simp
  have hbudget : expansion S * (demand A c₂ * r₁) ≤
      csm * reducedThickness cap thickness radius := calc
    expansion S * (demand A c₂ * r₁) =
        csm * (retention cap * (threshold A S csm c₂ cap * r₁)) := by
      rw [← mul_assoc, ← hc]
      ring
    _ ≤ csm * (retention cap * thickness) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge hret.le) hcsm.le
    _ ≤ csm * reducedThickness cap thickness radius :=
      mul_le_mul_of_nonneg_left hbounds.2.2.2 hcsm.le
  have ha : 0 < demand A c₂ * r₁ := mul_pos (demand_pos hA) hr₁
  refine ⟨ht, hR, hbounds.1, ha,
    mul_le_mul_of_nonneg_right (le_max_left _ _) hr₁.le, ?_, ?_, ?_⟩
  · calc
      A * (r₁ / c₂) = (A / c₂) * r₁ := by ring
      _ ≤ demand A c₂ * r₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr₁.le
  · have hle : demand A c₂ * r₁ ≤ expansion S * (demand A c₂ * r₁) := by
      simpa only [one_mul, expansion] using
        (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) S) ha.le)
    exact hle.trans hbudget
  · exact (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) S) ha.le).trans hbudget

/-- The threshold is chosen before any target radii. Reducing the thickness
achieves a strict normalized smoothing budget while keeping all scale room. -/
theorem exists_uniform_threshold {A S csm c₂ budget : ℝ}
    (hA : 0 < A) (hcsm : 0 < csm) (hb : 0 < budget) :
    ∃ C : ℝ, 0 < C ∧ ∀ r₁ thickness radius : ℝ, 0 < r₁ →
      C * r₁ ≤ thickness → thickness ≤ radius / 6 →
      ∃ t a : ℝ, t = reducedThickness (smoothingCap budget) thickness radius ∧
        0 < t ∧ t ≤ thickness ∧ t / (radius / 6) < budget ∧
        0 < a ∧ A * r₁ ≤ a ∧ A * (r₁ / c₂) ≤ a ∧
        a ≤ csm * t ∧ S * a ≤ csm * t := by
  refine ⟨threshold A S csm c₂ (smoothingCap budget),
    threshold_pos hA hcsm (smoothingCap_spec hb).1, ?_⟩
  intro r₁ thickness radius hr₁ hlarge hthin
  have h := replacement_room hA hcsm (smoothingCap_spec hb).1 hr₁ hlarge hthin
  exact ⟨_, demand A c₂ * r₁, rfl, h.2.2.1,
    min_le_left _ _, reducedThickness_normalized_lt hb h.2.1,
    h.2.2.2⟩

/-- The usual ratio threshold is obtained from the thickness threshold:
`T = C / α`. No lower bound on `α` other than positivity is introduced. -/
theorem ratio_implies_thickness {C α r₁ thickness radius : ℝ}
    (hα : 0 < α) (hscale : (C / α) * r₁ ≤ radius)
    (hratio : α * radius ≤ thickness) : C * r₁ ≤ thickness := by
  have h := mul_le_mul_of_nonneg_left hscale hα.le
  have hc : α * ((C / α) * r₁) = C * r₁ := by field_simp
  rw [hc] at h
  exact h.trans hratio

/-- A fixed positive target ratio has the explicit positive threshold `C / α`. -/
theorem ratio_threshold_pos {C α : ℝ} (hC : 0 < C) (hα : 0 < α) : 0 < C / α :=
  div_pos hC hα

/-- Specializing the target thickness to `α * radius` supplies both hypotheses
of the uniform arithmetic theorem whenever `0 < α ≤ 1/6`. -/
theorem exact_ratio_bounds {C α r₁ radius : ℝ} (hα : 0 < α)
    (hαthin : α ≤ 1 / 6) (hR : 0 ≤ radius)
    (hscale : (C / α) * r₁ ≤ radius) :
    C * r₁ ≤ α * radius ∧ α * radius ≤ radius / 6 := by
  refine ⟨ratio_implies_thickness hα hscale le_rfl, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hαthin hR]

end ExtendibilityPaper.Geometry.SmoothReplacementScales

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.retention_pos,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.demand_pos,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.threshold_pos,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.reducedThickness_bounds,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.reducedThickness_normalized_le,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.smoothingCap_spec,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.reducedThickness_normalized_lt,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.replacement_room,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.exists_uniform_threshold,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.ratio_implies_thickness,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.ratio_threshold_pos,
      ``ExtendibilityPaper.Geometry.SmoothReplacementScales.exact_ratio_bounds] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
