import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Explicit inversion charts for the closed Euclidean unit ball

Inversion with radius `sqrt 2` at the negative coordinate pole sends the
closed unit ball, minus that pole, onto the standard Euclidean half-space.
The second chart is obtained by antipodal reflection. All inverse maps,
subtype membership, and continuity statements are proved explicitly.
-/

noncomputable section
open EuclideanGeometry
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.RoundBall

abbrev Source (d : ℕ) := Metric.closedBall (0 : Ambient d) 1
abbrev UnitBall (d : ℕ) := Source d

variable (d : ℕ) [NeZero d]

/-- The distinguished positive coordinate pole. -/
def e0 : Ambient d := EuclideanSpace.single 0 1

@[simp] theorem norm_e0 : ‖e0 d‖ = 1 := by simp [e0]
@[simp] theorem e0_zero : e0 d 0 = 1 := by simp [e0]

@[simp] theorem inner_e0 (x : Ambient d) : inner ℝ x (e0 d) = x 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

theorem e0_ne_neg_e0 : e0 d ≠ -e0 d := by
  intro h
  have h0 := congrArg (fun x : Ambient d => x 0) h
  norm_num at h0

theorem sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity

omit [NeZero d] in
/-- The scalar identity underlying both half-space charts. -/
theorem inner_inversion_unit_pole {p x : Ambient d} (hp : ‖p‖ = 1) (hx : x ≠ p) :
    inner ℝ (inversion p (Real.sqrt 2) x) p = (‖x‖ ^ 2 - 1) / (dist x p) ^ 2 := by
  have hd : dist x p ≠ 0 := dist_ne_zero.mpr hx
  have hs : (dist x p) ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x p + 1 := by
    simpa only [dist_eq_norm, hp, one_pow] using norm_sub_sq_real x p
  rw [inversion_def]
  simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, hp, one_pow, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  nlinarith

omit [NeZero d] in
theorem norm_le_one_iff_inversion_inner_nonpos {p x : Ambient d}
    (hp : ‖p‖ = 1) (hx : x ≠ p) :
    ‖x‖ ≤ 1 ↔ inner ℝ (inversion p (Real.sqrt 2) x) p ≤ 0 := by
  rw [inner_inversion_unit_pole d hp hx]
  have hden : 0 < (dist x p) ^ 2 := sq_pos_of_pos (dist_pos.mpr hx)
  rw [div_le_iff₀ hden, zero_mul]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

omit [NeZero d] in
theorem norm_eq_one_iff_inversion_inner_eq_zero {p x : Ambient d}
    (hp : ‖p‖ = 1) (hx : x ≠ p) :
    ‖x‖ = 1 ↔ inner ℝ (inversion p (Real.sqrt 2) x) p = 0 := by
  rw [inner_inversion_unit_pole d hp hx]
  have hd : (dist x p) ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hx)
  simp only [div_eq_zero_iff, hd, or_false]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem norm_le_one_iff_minus_inversion_nonneg {x : Ambient d} (hx : x ≠ -e0 d) :
    ‖x‖ ≤ 1 ↔ 0 ≤ inversion (-e0 d) (Real.sqrt 2) x 0 := by
  simpa only [inner_neg_right, inner_e0, neg_nonpos] using
    norm_le_one_iff_inversion_inner_nonpos d (by simp) hx

theorem halfSpace_ne_minus_pole (y : EuclideanHalfSpace d) : y.val ≠ -e0 d := by
  intro h
  have h0 := congrArg (fun x : Ambient d => x 0) h
  have hy := y.property
  simp only [PiLp.neg_apply, e0_zero] at h0
  linarith

theorem minus_inverse_ne_pole (y : EuclideanHalfSpace d) :
    inversion (-e0 d) (Real.sqrt 2) y.val ≠ -e0 d := by
  exact fun h => halfSpace_ne_minus_pole d y
    ((inversion_eq_center (sqrt_two_ne_zero)).mp h)

theorem minus_inverse_mem_ball (y : EuclideanHalfSpace d) :
    inversion (-e0 d) (Real.sqrt 2) y.val ∈ Metric.closedBall (0 : Ambient d) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_le_one_iff_minus_inversion_nonneg d (minus_inverse_ne_pole d y)).mpr
  rw [inversion_inversion _ sqrt_two_ne_zero]
  exact y.property

def minusMap (x : Source d) : EuclideanHalfSpace d :=
  if hx : x.val = -e0 d then 0 else
    ⟨inversion (-e0 d) (Real.sqrt 2) x.val,
      (norm_le_one_iff_minus_inversion_nonneg d hx).mp
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)⟩

def minusInverse (y : EuclideanHalfSpace d) : Source d :=
  ⟨inversion (-e0 d) (Real.sqrt 2) y.val, minus_inverse_mem_ball d y⟩

theorem minusMap_apply {x : Source d} (hx : x.val ≠ -e0 d) :
    (minusMap d x).val = inversion (-e0 d) (Real.sqrt 2) x.val := by
  simp only [minusMap, dite_eq_right hx]

@[simp] theorem minusInverse_apply (y : EuclideanHalfSpace d) :
    (minusInverse d y).val = inversion (-e0 d) (Real.sqrt 2) y.val := rfl

theorem minusMap_inverse (y : EuclideanHalfSpace d) :
    minusMap d (minusInverse d y) = y := by
  apply Subtype.ext
  rw [minusMap_apply d (minus_inverse_ne_pole d y), minusInverse_apply,
    inversion_inversion _ sqrt_two_ne_zero]

theorem minusInverse_map {x : Source d} (hx : x.val ≠ -e0 d) :
    minusInverse d (minusMap d x) = x := by
  apply Subtype.ext
  rw [minusInverse_apply, minusMap_apply d hx, inversion_inversion _ sqrt_two_ne_zero]

theorem continuousOn_minusMap : ContinuousOn (minusMap d) {x : Source d | x.val ≠ -e0 d} := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  exact (continuousOn_const.inversion continuousOn_const
    continuous_subtype_val.continuousOn (fun _ hx => hx)).congr
    (fun _ hx => minusMap_apply d hx)

theorem continuous_minusInverse : Continuous (minusInverse d) := by
  exact (continuous_const.inversion continuous_const continuous_subtype_val
    (halfSpace_ne_minus_pole d)).subtype_mk _

/-- The chart excluding the negative coordinate pole, with the entire
Euclidean half-space as target. -/
def chartMinus : OpenPartialHomeomorph (Source d) (EuclideanHalfSpace d) where
  toFun := minusMap d
  invFun := minusInverse d
  source := {x | x.val ≠ -e0 d}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun y _ => minus_inverse_ne_pole d y
  left_inv' := fun _ hx => minusInverse_map d hx
  right_inv' := fun y _ => minusMap_inverse d y
  open_source := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_minusMap d
  continuousOn_invFun := (continuous_minusInverse d).continuousOn

@[simp] theorem mem_chartMinus_source (x : Source d) :
    x ∈ (chartMinus d).source ↔ x.val ≠ -e0 d := Iff.rfl

@[simp] theorem chartMinus_target : (chartMinus d).target = Set.univ := rfl

theorem chartMinus_apply {x : Source d} (hx : x.val ≠ -e0 d) :
    (chartMinus d x).val = inversion (-e0 d) (Real.sqrt 2) x.val := minusMap_apply d hx

@[simp] theorem chartMinus_symm_apply (y : EuclideanHalfSpace d) :
    ((chartMinus d).symm y).val = inversion (-e0 d) (Real.sqrt 2) y.val := rfl

omit [NeZero d] in
theorem inversion_neg (p x : Ambient d) (R : ℝ) :
    inversion (-p) R (-x) = -inversion p R x := by
  simp only [inversion_def, dist_neg_neg, vsub_eq_sub, vadd_eq_add]
  module

theorem norm_le_one_iff_plus_inversion_nonneg {x : Ambient d} (hx : x ≠ e0 d) :
    ‖x‖ ≤ 1 ↔ 0 ≤ (-inversion (e0 d) (Real.sqrt 2) x) 0 := by
  simpa only [inner_e0, PiLp.neg_apply, neg_nonneg] using
    norm_le_one_iff_inversion_inner_nonpos d (norm_e0 d) hx

def negSource (x : Source d) : Source d :=
  ⟨-x.val, by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using x.property⟩

omit [NeZero d] in
@[simp] theorem negSource_apply (x : Source d) : (negSource d x).val = -x.val := rfl

omit [NeZero d] in
@[simp] theorem negSource_negSource (x : Source d) : negSource d (negSource d x) = x := by
  apply Subtype.ext
  simp

omit [NeZero d] in
theorem continuous_negSource : Continuous (negSource d) :=
  continuous_subtype_val.neg.subtype_mk _

theorem negSource_ne_minus_pole_iff (x : Source d) :
    (negSource d x).val ≠ -e0 d ↔ x.val ≠ e0 d := by
  constructor
  · intro h hx
    apply h
    change -x.val = -e0 d
    rw [hx]
  · intro h hx
    apply h
    simpa only [negSource_apply, neg_neg] using congrArg Neg.neg hx

def plusMap (x : Source d) : EuclideanHalfSpace d := minusMap d (negSource d x)

def plusInverse (y : EuclideanHalfSpace d) : Source d := negSource d (minusInverse d y)

theorem plusMap_apply {x : Source d} (hx : x.val ≠ e0 d) :
    (plusMap d x).val = -inversion (e0 d) (Real.sqrt 2) x.val := by
  change (minusMap d (negSource d x)).val = _
  rw [minusMap_apply d ((negSource_ne_minus_pole_iff d x).mpr hx)]
  exact inversion_neg d (e0 d) x.val (Real.sqrt 2)

theorem plusInverse_apply (y : EuclideanHalfSpace d) :
    (plusInverse d y).val = inversion (e0 d) (Real.sqrt 2) (-y.val) := by
  change -inversion (-e0 d) (Real.sqrt 2) y.val = _
  simpa only [neg_neg] using (inversion_neg d (-e0 d) y.val (Real.sqrt 2)).symm

theorem plus_inverse_ne_pole (y : EuclideanHalfSpace d) : (plusInverse d y).val ≠ e0 d := by
  intro h
  apply minus_inverse_ne_pole d y
  simpa only [plusInverse, negSource_apply, minusInverse_apply, neg_neg] using
    congrArg Neg.neg h

theorem plusMap_inverse (y : EuclideanHalfSpace d) : plusMap d (plusInverse d y) = y := by
  simp only [plusMap, plusInverse, negSource_negSource, minusMap_inverse]

theorem plusInverse_map {x : Source d} (hx : x.val ≠ e0 d) :
    plusInverse d (plusMap d x) = x := by
  change negSource d (minusInverse d (minusMap d (negSource d x))) = x
  rw [minusInverse_map d ((negSource_ne_minus_pole_iff d x).mpr hx), negSource_negSource]

theorem continuousOn_plusMap : ContinuousOn (plusMap d) {x : Source d | x.val ≠ e0 d} :=
  (continuousOn_minusMap d).comp (continuous_negSource d).continuousOn
    (fun x hx => (negSource_ne_minus_pole_iff d x).mpr hx)

theorem continuous_plusInverse : Continuous (plusInverse d) :=
  (continuous_negSource d).comp (continuous_minusInverse d)

/-- The antipodal chart excludes the positive coordinate pole. Its ambient
formula is negative inversion at that pole, and its target is the full half-space. -/
def chartPlus : OpenPartialHomeomorph (Source d) (EuclideanHalfSpace d) where
  toFun := plusMap d
  invFun := plusInverse d
  source := {x | x.val ≠ e0 d}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun y _ => plus_inverse_ne_pole d y
  left_inv' := fun _ hx => plusInverse_map d hx
  right_inv' := fun y _ => plusMap_inverse d y
  open_source := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_plusMap d
  continuousOn_invFun := (continuous_plusInverse d).continuousOn

@[simp] theorem mem_chartPlus_source (x : Source d) :
    x ∈ (chartPlus d).source ↔ x.val ≠ e0 d := Iff.rfl

@[simp] theorem chartPlus_target : (chartPlus d).target = Set.univ := rfl

theorem chartPlus_apply {x : Source d} (hx : x.val ≠ e0 d) :
    (chartPlus d x).val = -inversion (e0 d) (Real.sqrt 2) x.val := plusMap_apply d hx

@[simp] theorem chartPlus_symm_apply (y : EuclideanHalfSpace d) :
    ((chartPlus d).symm y).val = inversion (e0 d) (Real.sqrt 2) (-y.val) :=
  plusInverse_apply d y

/-- On the negative-pole chart, half-space boundary means exactly unit norm. -/
theorem chartMinus_coord_zero_iff {x : Source d} (hx : x.val ≠ -e0 d) :
    (chartMinus d x).val 0 = 0 ↔ ‖x.val‖ = 1 := by
  rw [chartMinus_apply d hx]
  simpa only [inner_neg_right, inner_e0, neg_eq_zero] using
    (norm_eq_one_iff_inversion_inner_eq_zero d (by simp) hx).symm

/-- The reflected chart has precisely the same geometric boundary criterion. -/
theorem chartPlus_coord_zero_iff {x : Source d} (hx : x.val ≠ e0 d) :
    (chartPlus d x).val 0 = 0 ↔ ‖x.val‖ = 1 := by
  rw [chartPlus_apply d hx]
  simpa only [PiLp.neg_apply, neg_eq_zero, inner_e0] using
    (norm_eq_one_iff_inversion_inner_eq_zero d (norm_e0 d) hx).symm

def poleMinus : Source d := ⟨-e0 d, by simp⟩
def polePlus : Source d := ⟨e0 d, by simp⟩

@[simp] theorem chartMinus_pole : chartMinus d (poleMinus d) = 0 := by
  change minusMap d (poleMinus d) = 0
  simp [minusMap, poleMinus]

@[simp] theorem chartPlus_pole : chartPlus d (polePlus d) = 0 := by
  change minusMap d (negSource d (polePlus d)) = 0
  simp [minusMap, negSource, polePlus]

/-- The two explicitly constructed chart domains cover the closed ball. -/
theorem chart_sources_cover (x : Source d) :
    x ∈ (chartMinus d).source ∨ x ∈ (chartPlus d).source := by
  by_cases h : x.val = -e0 d
  · right
    exact fun hx => e0_ne_neg_e0 d (hx.symm.trans h)
  · exact Or.inl h

theorem chart_source_union : (chartMinus d).source ∪ (chartPlus d).source = Set.univ := by
  exact Set.eq_univ_of_forall (chart_sources_cover d)

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.inner_inversion_unit_pole,
      ``ExtendibilityPaper.Geometry.RoundBall.norm_le_one_iff_minus_inversion_nonneg,
      ``ExtendibilityPaper.Geometry.RoundBall.norm_le_one_iff_plus_inversion_nonneg,
      ``ExtendibilityPaper.Geometry.RoundBall.norm_eq_one_iff_inversion_inner_eq_zero,
      ``ExtendibilityPaper.Geometry.RoundBall.minus_inverse_mem_ball,
      ``ExtendibilityPaper.Geometry.RoundBall.chartMinus,
      ``ExtendibilityPaper.Geometry.RoundBall.chartPlus,
      ``ExtendibilityPaper.Geometry.RoundBall.chartMinus_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.chartPlus_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.chartMinus_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.chartPlus_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.chartMinus_coord_zero_iff,
      ``ExtendibilityPaper.Geometry.RoundBall.chartPlus_coord_zero_iff,
      ``ExtendibilityPaper.Geometry.RoundBall.chart_sources_cover] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
