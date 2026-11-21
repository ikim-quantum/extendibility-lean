import ExtendibilityPaper.Geometry.DoubledSourceLocal
import Mathlib.Topology.Order.OrderClosed

/-!
# Continuous displacements preserving actual doubled-source occurrences

The original source height determines the retained copy. A continuous
physical displacement lifts continuously when both closed sign halves stay
in their native physical pieces and every zero-height point moves into the
shared set. No global injectivity, gluing inverse, or replacement source is
assumed. All auxiliary heights still use the original shared set.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E : Type*} [MetricSpace E] {Z : Type*}
variable {A B G : Set E} (p : Z → Source A B G) (y : Z → E)
  (hA : ∀z, 0≤(p z).val.2 → y z∈A)
  (hB : ∀z, (p z).val.2≤0 → y z∈B)

/-- The literal displaced source point, retaining the original sign label. -/
def sourcePreservingLift (z : Z) : Source A B G := by
  classical
  refine ⟨if 0≤(p z).val.2 then upper G (y z) else lower G (y z),?_⟩
  split_ifs with hz
  · exact Or.inl ⟨y z,hA z hz,rfl⟩
  · exact Or.inr ⟨y z,hB z (le_of_lt (lt_of_not_ge hz)),rfl⟩

theorem sourcePreservingLift_val (z : Z) :
    (sourcePreservingLift p y hA hB z).val=
      if 0≤(p z).val.2 then upper G (y z) else lower G (y z) := by
  classical
  rfl

@[simp] theorem sourcePreservingLift_physical (z : Z) :
    physical A B G (sourcePreservingLift p y hA hB z)=y z := by
  classical
  change (sourcePreservingLift p y hA hB z).val.1=y z
  rw [sourcePreservingLift_val]
  split_ifs <;> rfl

/-- The positive closed half keeps the literal left occurrence. -/
theorem sourcePreservingLift_eq_left (z : Z) (hz : 0≤(p z).val.2) :
    sourcePreservingLift p y hA hB z=left A B G ⟨y z,hA z hz⟩ := by
  classical
  apply Subtype.ext
  rw [sourcePreservingLift_val,ite_eq_left hz]
  rfl

/-- On the open negative half the original right occurrence is immediate. -/
theorem sourcePreservingLift_eq_right_of_neg (z : Z) (hz : (p z).val.2<0) :
    sourcePreservingLift p y hA hB z=right A B G ⟨y z,hB z hz.le⟩ := by
  classical
  apply Subtype.ext
  rw [sourcePreservingLift_val,ite_eq_right (not_le.mpr hz)]
  rfl

/-- At a shared target the two literal graph values agree. -/
theorem sourcePreservingLift_val_of_mem_shared (z : Z) (hz : y z∈G) :
    (sourcePreservingLift p y hA hB z).val=(y z,0) := by
  classical
  rw [sourcePreservingLift_val]
  simp only [upper,lower,infDist_zero_of_mem hz,neg_zero,ite_self]

variable (hzero : ∀z, (p z).val.2=0 → y z∈G)

include hzero in
/-- The negative closed half also keeps the right occurrence; at zero the
identification is proved from actual membership of the displaced point in G. -/
theorem sourcePreservingLift_eq_right (z : Z) (hz : (p z).val.2≤0) :
    sourcePreservingLift p y hA hB z=right A B G ⟨y z,hB z hz⟩ := by
  rcases hz.lt_or_eq with hz | hz
  · exact sourcePreservingLift_eq_right_of_neg p y hA hB z hz
  · apply Subtype.ext
    rw [sourcePreservingLift_val_of_mem_shared p y hA hB z (hzero z hz)]
    simp only [right,lower,infDist_zero_of_mem (hzero z hz),neg_zero]

include hzero in
/-- The explicit graph-valued lift is continuous across the original seam. -/
theorem continuous_sourcePreservingLift [TopologicalSpace Z] (hp : Continuous p) (hy : Continuous y) :
    Continuous (sourcePreservingLift p y hA hB) := by
  classical
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun z => if 0≤(p z).val.2 then upper G (y z) else lower G (y z))
  apply ((continuous_upper G).comp hy).if_le ((continuous_lower G).comp hy)
    continuous_const (continuous_snd.comp (continuous_subtype_val.comp hp))
  intro z hz
  have hG := hzero z hz.symm
  simp only [Function.comp_apply,upper,lower,infDist_zero_of_mem hG,neg_zero]

/-- The construction fixes every point whose physical coordinate is unchanged,
including both distinct occurrences in an unshared physical overlap. -/
theorem sourcePreservingLift_eq_original (z : Z) (hy : y z=physical A B G (p z)) :
    sourcePreservingLift p y hA hB z=p z := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · exact (sourcePreservingLift_physical p y hA hB z).trans hy
  · rw [sourcePreservingLift_val]
    split_ifs with hz
    · change infDist (y z) G=(p z).val.2
      rw [hy]
      exact (height_eq_of_nonneg (p z) hz).symm
    · change -infDist (y z) G=(p z).val.2
      rw [hy]
      exact (height_eq_of_nonpos (p z) (le_of_lt (lt_of_not_ge hz))).symm

/-- Equality on a chosen parameter set follows pointwise, without physical
injectivity on that set or anywhere else. -/
theorem sourcePreservingLift_eqOn_original {S : Set Z}
    (hy : EqOn y (fun z => physical A B G (p z)) S) :
    EqOn (sourcePreservingLift p y hA hB) p S :=
  fun z hz => sourcePreservingLift_eq_original p y hA hB z (hy hz)

theorem sourcePreservingLift_eq_original_of_eq
    (hy : y=fun z => physical A B G (p z)) : sourcePreservingLift p y hA hB=p := by
  funext z
  exact sourcePreservingLift_eq_original p y hA hB z (congrFun hy z)

/-- Nonnegative-height source points remain in the nonnegative source half. -/
theorem sourcePreservingLift_height_nonneg (z : Z) (hz : 0≤(p z).val.2) :
    0≤(sourcePreservingLift p y hA hB z).val.2 := by
  rw [sourcePreservingLift_eq_left p y hA hB z hz]
  exact infDist_nonneg

include hzero in
/-- The corresponding assertion on the negative closed half uses exactly
the seam condition needed for continuity. -/
theorem sourcePreservingLift_height_nonpos (z : Z) (hz : (p z).val.2≤0) :
    (sourcePreservingLift p y hA hB z).val.2≤0 := by
  rw [sourcePreservingLift_eq_right p y hA hB hzero z hz]
  exact neg_nonpos.mpr infDist_nonneg

include hzero in
theorem sourcePreservingLift_height_zero (z : Z) (hz : (p z).val.2=0) :
    (sourcePreservingLift p y hA hB z).val.2=0 := by
  rw [sourcePreservingLift_val_of_mem_shared p y hA hB z (hzero z hz)]

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_val,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_physical,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eq_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eq_right_of_neg,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_val_of_mem_shared,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eq_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.continuous_sourcePreservingLift,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eq_original,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eqOn_original,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_eq_original_of_eq,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_height_nonneg,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_height_nonpos,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.sourcePreservingLift_height_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
