import ExtendibilityPaper.Geometry.RoundBallTameSphere

/-!
# Coordinate hemispheres on the actual round boundary

The two closed coordinate hemispheres cover the unit sphere and intersect
exactly in their equator. Their relative boundary points lie in that
equator. These facts use only continuity of the actual coordinate function;
no sphere-separation or sphere-topology assumptions are introduced.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.RoundBall

variable {d : ℕ}

/-- The closed hemisphere where the selected coordinate is nonpositive. -/
def lowerHemisphere (i : Fin d) : Set (Boundary d) := {n | n.val i ≤ 0}

/-- The closed hemisphere where the selected coordinate is nonnegative. -/
def upperHemisphere (i : Fin d) : Set (Boundary d) := {n | 0 ≤ n.val i}

/-- The actual coordinate equator, which is empty in ambient dimension one. -/
def coordinateEquator (i : Fin d) : Set (Boundary d) := {n | n.val i = 0}

/-- Coordinate evaluation is continuous on the actual sphere subtype. -/
theorem continuous_boundary_coordinate (i : Fin d) :
    Continuous (fun n : Boundary d => n.val i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val

theorem isClosed_lowerHemisphere (i : Fin d) : IsClosed (lowerHemisphere i) :=
  isClosed_le (continuous_boundary_coordinate i) continuous_const

theorem isClosed_upperHemisphere (i : Fin d) : IsClosed (upperHemisphere i) :=
  isClosed_le continuous_const (continuous_boundary_coordinate i)

theorem isClosed_coordinateEquator (i : Fin d) : IsClosed (coordinateEquator i) :=
  isClosed_eq (continuous_boundary_coordinate i) continuous_const

theorem isCompact_lowerHemisphere (i : Fin d) : IsCompact (lowerHemisphere i) :=
  (isClosed_lowerHemisphere i).isCompact

theorem isCompact_upperHemisphere (i : Fin d) : IsCompact (upperHemisphere i) :=
  (isClosed_upperHemisphere i).isCompact

theorem isCompact_coordinateEquator (i : Fin d) : IsCompact (coordinateEquator i) :=
  (isClosed_coordinateEquator i).isCompact

/-- Both closed coordinate hemispheres together are the entire boundary. -/
theorem lowerHemisphere_union_upperHemisphere (i : Fin d) :
    lowerHemisphere i ∪ upperHemisphere i = univ := by
  apply eq_univ_of_forall
  intro n
  exact le_total (n.val i) 0

/-- Their overlap is precisely the selected coordinate equator. -/
theorem lowerHemisphere_inter_upperHemisphere (i : Fin d) :
    lowerHemisphere i ∩ upperHemisphere i = coordinateEquator i := by
  ext n
  change (n.val i ≤ 0 ∧ 0 ≤ n.val i) ↔ n.val i = 0
  exact le_antisymm_iff.symm

theorem coordinateEquator_subset_lowerHemisphere (i : Fin d) :
    coordinateEquator i ⊆ lowerHemisphere i := fun _ hn => hn.le

theorem coordinateEquator_subset_upperHemisphere (i : Fin d) :
    coordinateEquator i ⊆ upperHemisphere i := fun _ hn => hn.ge

/-- Strict negative coordinate points are interior to the lower hemisphere
in the actual boundary topology. -/
theorem strict_lowerHemisphere_subset_interior (i : Fin d) :
    {n : Boundary d | n.val i < 0} ⊆ interior (lowerHemisphere i) := by
  apply interior_maximal ?_ (isOpen_lt (continuous_boundary_coordinate i) continuous_const)
  intro n hn
  exact (show n.val i < 0 from hn).le

/-- Strict positive coordinate points are interior to the upper hemisphere. -/
theorem strict_upperHemisphere_subset_interior (i : Fin d) :
    {n : Boundary d | 0 < n.val i} ⊆ interior (upperHemisphere i) := by
  apply interior_maximal ?_ (isOpen_lt continuous_const (continuous_boundary_coordinate i))
  intro n hn
  exact (show 0 < n.val i from hn).le

/-- Every lower-hemisphere point outside its relative interior lies in the
equator, including the degenerate zero-dimensional sphere case. -/
theorem lowerHemisphere_diff_interior_subset_equator (i : Fin d) :
    lowerHemisphere i \ interior (lowerHemisphere i) ⊆ coordinateEquator i := by
  intro n hn
  change n.val i = 0
  by_contra hne
  exact hn.2 (strict_lowerHemisphere_subset_interior i (lt_of_le_of_ne hn.1 hne))

/-- Every upper-hemisphere point outside its relative interior lies in the equator. -/
theorem upperHemisphere_diff_interior_subset_equator (i : Fin d) :
    upperHemisphere i \ interior (upperHemisphere i) ⊆ coordinateEquator i := by
  intro n hn
  change n.val i = 0
  by_contra hne
  exact hn.2 (strict_upperHemisphere_subset_interior i
    (lt_of_le_of_ne hn.1 (Ne.symm hne)))

/-- In ambient dimension one the two-point sphere has empty coordinate
equator; no nonemptiness premise is built into the preceding statements. -/
theorem coordinateEquator_one_eq_empty (i : Fin 1) : coordinateEquator i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  change n.val i = 0 at hn
  have hzero : n.val = 0 := by
    ext j
    simpa [Subsingleton.elim j i] using hn
  have hnorm : ‖n.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using n.property
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateEquator,
      ``ExtendibilityPaper.Geometry.RoundBall.continuous_boundary_coordinate,
      ``ExtendibilityPaper.Geometry.RoundBall.isClosed_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.isClosed_upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.isClosed_coordinateEquator,
      ``ExtendibilityPaper.Geometry.RoundBall.isCompact_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.isCompact_upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.isCompact_coordinateEquator,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphere_union_upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphere_inter_upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateEquator_subset_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateEquator_subset_upperHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.strict_lowerHemisphere_subset_interior,
      ``ExtendibilityPaper.Geometry.RoundBall.strict_upperHemisphere_subset_interior,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphere_diff_interior_subset_equator,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphere_diff_interior_subset_equator,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateEquator_one_eq_empty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
