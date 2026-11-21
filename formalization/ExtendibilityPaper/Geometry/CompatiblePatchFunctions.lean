import ExtendibilityPaper.Geometry.OneSidedSeamModel

/-!
# Two compatible defining functions with an exact smooth maximum

Subtract opposite one-sided positive-part approximations from a common
smooth maximum. At least one subtraction is zero at every point, so the
maximum of the resulting functions is exactly the common function.
This is a set identity for the exteriors, not just equality of boundaries.
-/

noncomputable section
open Set
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.CompatiblePatchFunctions

variable {X : Type*} (φ : ℝ → ℝ) (g l r : X → ℝ)

def left (x : X) : ℝ := g x-φ (r x-l x)
def right (x : X) : ℝ := g x-φ (l x-r x)

variable (hpos : ∀ t, 0≤φ t) (hzero : ∀ t≤0, φ t=0)

include hpos hzero in
theorem max_eq_common (x : X) : max (left φ g l r x) (right φ g l r x)=g x := by
  apply le_antisymm
  · exact max_le (sub_le_self _ (hpos _)) (sub_le_self _ (hpos _))
  · rcases le_total (r x) (l x) with h | h
    · have he : left φ g l r x=g x := by simp [left,hzero _ (sub_nonpos.mpr h)]
      rw [← he]
      exact le_max_left _ _
    · have he : right φ g l r x=g x := by simp [right,hzero _ (sub_nonpos.mpr h)]
      rw [← he]
      exact le_max_right _ _

include hpos hzero in
theorem union_closed_exteriors (w : ℝ) :
    {x | w≤left φ g l r x} ∪ {x | w≤right φ g l r x} = {x | w≤g x} := by
  ext x
  change (w≤left φ g l r x ∨ w≤right φ g l r x) ↔ w≤g x
  rw [← le_max_iff,max_eq_common φ g l r hpos hzero]

include hpos hzero in
theorem inter_closed_holes (w : ℝ) :
    {x | left φ g l r x≤w} ∩ {x | right φ g l r x≤w} = {x | g x≤w} := by
  ext x
  change (left φ g l r x≤w ∧ right φ g l r x≤w) ↔ g x≤w
  rw [← max_le_iff,max_eq_common φ g l r hpos hzero]

include hpos hzero in
theorem inter_open_holes (w : ℝ) :
    {x | left φ g l r x<w} ∩ {x | right φ g l r x<w} = {x | g x<w} := by
  ext x
  change (left φ g l r x<w ∧ right φ g l r x<w) ↔ g x<w
  rw [← max_lt_iff,max_eq_common φ g l r hpos hzero]

private theorem max_sub_positivePart (u v : ℝ) : max u v-max 0 (v-u)=u := by
  rcases le_total u v with h | h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero]

include hpos in
/-- The correction moves a defining function upward when the common
function dominates both original functions. Thus it only removes hole points. -/
theorem left_le_common_and_ge_original
    (hle : ∀ t, φ t≤max 0 t) (x : X) (hl : l x≤g x) (hr : r x≤g x) :
    l x≤left φ g l r x ∧ left φ g l r x≤g x := by
  have hm : max (l x) (r x)≤g x := max_le hl hr
  have he := max_sub_positivePart (l x) (r x)
  constructor
  · change l x≤g x-φ (r x-l x)
    linarith [hle (r x-l x)]
  · exact sub_le_self _ (hpos _)

/-- Approximation of each original distance is proved from the errors of
the actual two smoothings and their common smoothing. -/
theorem left_error_bounds {ρ δ : ℝ} (_hρ : 0≤ρ)
    (hdefect : ∀ t, 0≤max 0 t-φ t ∧ max 0 t-φ t≤δ)
    (x : X) {L R : ℝ} (hl : |l x-L|≤ρ) (hr : |r x-R|≤ρ)
    (hg : |g x-max L R|≤ρ) :
    L-(3*ρ+δ)≤left φ g l r x ∧ left φ g l r x≤L+(3*ρ+δ) := by
  have hδ : 0≤δ := le_trans (hdefect 0).1 (hdefect 0).2
  have hl' := abs_le.mp hl
  have hr' := abs_le.mp hr
  have hg' := abs_le.mp hg
  have hmax : |max (l x) (r x)-max L R|≤ρ := by
    apply abs_le.mpr
    constructor
    · have he : max L R≤max (l x) (r x)+ρ := by
        apply max_le <;> linarith [le_max_left (l x) (r x),le_max_right (l x) (r x)]
      linarith
    · have he : max (l x) (r x)≤max L R+ρ := by
        apply max_le <;> linarith [le_max_left L R,le_max_right L R]
      linarith
  have hm := abs_le.mp hmax
  have he := max_sub_positivePart (l x) (r x)
  have hd := hdefect (r x-l x)
  change L-(3*ρ+δ)≤g x-φ (r x-l x) ∧ g x-φ (r x-l x)≤L+(3*ρ+δ)
  constructor <;> linarith

theorem right_error_bounds {ρ δ : ℝ} (hρ : 0≤ρ)
    (hdefect : ∀ t, 0≤max 0 t-φ t ∧ max 0 t-φ t≤δ)
    (x : X) {L R : ℝ} (hl : |l x-L|≤ρ) (hr : |r x-R|≤ρ)
    (hg : |g x-max L R|≤ρ) :
    R-(3*ρ+δ)≤right φ g l r x ∧ right φ g l r x≤R+(3*ρ+δ) := by
  apply left_error_bounds φ g r l hρ hdefect x hr hl
  simpa only [max_comm] using hg

section Smooth
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiff_left (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (left φ g l r) := hg.sub (hφ.comp (hr.sub hl))

theorem contDiff_right (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (right φ g l r) := hg.sub (hφ.comp (hl.sub hr))

end Smooth
end ExtendibilityPaper.Geometry.CompatiblePatchFunctions

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.max_eq_common,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.union_closed_exteriors,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.inter_closed_holes,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.inter_open_holes,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.left_le_common_and_ge_original,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.left_error_bounds,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.right_error_bounds,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.contDiff_left,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.contDiff_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
