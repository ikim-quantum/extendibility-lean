import ExtendibilityPaper.Geometry.RoundBallTame
import ExtendibilityPaper.Geometry.TameParameterCollar
import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-!
# The completed round ball is the larger physical round ball

The actual attached source, including its original seam and new outer
boundary, is identified with the closed ball of radius `r+a`. This supplies
continuous physical sections on every contained set, in particular on open
reference balls, without any exclusion of spins on boundary spheres.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundBall

open WorkingCollar

variable (d : ℕ) [NeZero d]

abbrev completedPhysicalMap (center : Ambient d) (r : ℝ) (hr : 0 < r) (a : ℝ) :=
  (point d center r hr).completedMap a

theorem completedPhysicalMap_original (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (x : Source d) :
    completedPhysicalMap d center r hr a (original (boundary d) a x) = center + r • x.val :=
  (point d center r hr).completedMap_original a x

theorem completedPhysicalMap_outer (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (p : Boundary d × Icc (-a) 0) :
    completedPhysicalMap d center r hr a (outer (boundary d) a p) =
      center + (r - p.2.val) • (p.1 : Ambient d) := by
  unfold completedPhysicalMap
  rw [TameParameterSpace.Point.completedMap_outer]
  change center + r • (p.1 : Ambient d) - p.2.val • (p.1 : Ambient d) = _
  rw [sub_smul]
  abel

/-- The two pieces have one common radial formula in the completion coordinates. -/
theorem completedPhysicalMap_formula (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (z : Completion (boundary d) a) :
    completedPhysicalMap d center r hr a z = center + (r - z.val.2) • z.val.1.val := by
  obtain ⟨w, rfl⟩ := cover_surjective (boundary d) a z
  cases w with
  | inl x =>
    change completedPhysicalMap d center r hr a (original (boundary d) a x) =
      center + (r - 0) • x.val
    rw [completedPhysicalMap_original]
    rw [sub_zero]
  | inr p => exact completedPhysicalMap_outer d center r hr a p

theorem completion_height_nonpos (a : ℝ) (z : Completion (boundary d) a) : z.val.2 ≤ 0 :=
  z.property.elim (fun h => h.le) (fun h => h.2.2)

theorem completion_height_ge (a : ℝ) (ha : 0 ≤ a) (z : Completion (boundary d) a) :
    -a ≤ z.val.2 := by
  rcases z.property with hz | hz
  · rw [hz]
    exact neg_nonpos.mpr ha
  · exact hz.2.1

theorem radius_sub_height_pos (r : ℝ) (hr : 0 < r) (a : ℝ)
    (z : Completion (boundary d) a) : 0 < r - z.val.2 :=
  sub_pos.mpr ((completion_height_nonpos d a z).trans_lt hr)

theorem completedPhysicalMap_norm (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (z : Completion (boundary d) a) :
    ‖completedPhysicalMap d center r hr a z - center‖ = (r - z.val.2) * ‖z.val.1.val‖ := by
  rw [completedPhysicalMap_formula, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (radius_sub_height_pos d r hr a z)]

/-- The signed outer height is recoverable from the physical point, also at the seam. -/
theorem completion_height_eq_min (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (z : Completion (boundary d) a) :
    z.val.2 = min (r - ‖completedPhysicalMap d center r hr a z - center‖) 0 := by
  rw [completedPhysicalMap_norm]
  rcases z.property with ht | ⟨⟨n, hn⟩, ht⟩
  · rw [ht, sub_zero]
    have hnorm := RadialCollar.norm_ball_le z.val.1
    have hh : 0 ≤ r - r * ‖z.val.1.val‖ := by nlinarith
    exact (min_eq_right hh).symm
  · have hnorm : ‖z.val.1.val‖ = 1 := by
      rw [← hn]
      exact RadialCollar.norm_sphere n
    rw [hnorm, mul_one, sub_sub_cancel, min_eq_left ht.2]

theorem completedPhysicalMap_injective (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) : Function.Injective (completedPhysicalMap d center r hr a) := by
  intro z w h
  have ht : z.val.2 = w.val.2 := by
    rw [completion_height_eq_min d center r hr a z, completion_height_eq_min d center r hr a w, h]
  rw [completedPhysicalMap_formula, completedPhysicalMap_formula, ht] at h
  have hbase : z.val.1.val = w.val.1.val :=
    smul_right_injective (Ambient d) (radius_sub_height_pos d r hr a w).ne' (add_left_cancel h)
  exact Subtype.ext (Prod.ext (Subtype.ext hbase) ht)

theorem completedPhysicalMap_mem_closedBall (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (z : Completion (boundary d) a) :
    completedPhysicalMap d center r hr a z ∈ Metric.closedBall center (r+a) := by
  rw [Metric.mem_closedBall, dist_eq_norm, completedPhysicalMap_norm]
  have hnorm := RadialCollar.norm_ball_le z.val.1
  have hpos := radius_sub_height_pos d r hr a z
  have hlow := completion_height_ge d a ha z
  nlinarith

theorem completedPhysicalMap_range (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) :
    range (completedPhysicalMap d center r hr a) = Metric.closedBall center (r+a) := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact completedPhysicalMap_mem_closedBall d center r hr a ha z
  · intro y hy
    have hyR : ‖y-center‖ ≤ r+a := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    by_cases hy0 : ‖y-center‖ ≤ r
    · have hyball : y ∈ Metric.closedBall center r := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hy0
      obtain ⟨x, hx⟩ := (physicalMap_range d center r hr).symm ▸ hyball
      exact ⟨original (boundary d) a x, (completedPhysicalMap_original d center r hr a x).trans hx⟩
    · have hynorm : 0 < ‖y-center‖ := hr.trans (lt_of_not_ge hy0)
      let n : Boundary d := ⟨‖y-center‖⁻¹ • (y-center), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ hynorm.ne']⟩
      let t : Icc (-a) 0 := ⟨r - ‖y-center‖, by constructor <;> linarith⟩
      refine ⟨outer (boundary d) a (n,t), ?_⟩
      rw [completedPhysicalMap_outer]
      change center + (r - (r - ‖y-center‖)) • (‖y-center‖⁻¹ • (y-center)) = y
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hynorm.ne', one_smul]
      abel

/-- The completed physical map, with its literal closed-ball codomain. -/
def completedToBall (center : Ambient d) (r : ℝ) (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a)
    (z : Completion (boundary d) a) : Metric.closedBall center (r+a) :=
  ⟨completedPhysicalMap d center r hr a z, completedPhysicalMap_mem_closedBall d center r hr a ha z⟩

theorem completedToBall_bijective (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) : Function.Bijective (completedToBall d center r hr a ha) := by
  constructor
  · intro z w h
    exact completedPhysicalMap_injective d center r hr a (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ range (completedPhysicalMap d center r hr a) := by
      rw [completedPhysicalMap_range d center r hr a ha]
      exact y.property
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩

/-- This is the actual completed source, not a replacement source or quotient of
physical occurrences. The homeomorphism is the completed physical map itself. -/
def completedHomeomorph (center : Ambient d) (r : ℝ) (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) :
    Completion (boundary d) a ≃ₜ Metric.closedBall center (r+a) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (completedToBall d center r hr a ha)
      (completedToBall_bijective d center r hr a ha))
    (((point d center r hr).continuous_completedMap a).subtype_mk _)

@[simp] theorem completedHomeomorph_apply_val (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (z : Completion (boundary d) a) :
    (completedHomeomorph d center r hr a ha z).val = completedPhysicalMap d center r hr a z := rfl

@[simp] theorem completedHomeomorph_symm_rightInverse (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (y : Metric.closedBall center (r+a)) :
    completedPhysicalMap d center r hr a ((completedHomeomorph d center r hr a ha).symm y) = y.val :=
  congrArg Subtype.val ((completedHomeomorph d center r hr a ha).apply_symm_apply y)

/-- Restrict the genuine inverse to any physical set contained in the larger ball. -/
def completedSection (center : Ambient d) (r : ℝ) (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a)
    (U : Set (Ambient d)) (hU : U ⊆ Metric.closedBall center (r+a)) :
    U → Completion (boundary d) a :=
  fun y => (completedHomeomorph d center r hr a ha).symm ⟨y.val, hU y.property⟩

theorem continuous_completedSection (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (U : Set (Ambient d)) (hU : U ⊆ Metric.closedBall center (r+a)) :
    Continuous (completedSection d center r hr a ha U hU) :=
  (completedHomeomorph d center r hr a ha).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem completedSection_rightInverse (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (U : Set (Ambient d)) (hU : U ⊆ Metric.closedBall center (r+a))
    (y : U) :
    completedPhysicalMap d center r hr a (completedSection d center r hr a ha U hU y) = y.val :=
  completedHomeomorph_symm_rightInverse d center r hr a ha _

theorem completedSection_range (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (U : Set (Ambient d)) (hU : U ⊆ Metric.closedBall center (r+a)) :
    range (completedSection d center r hr a ha U hU) = completedPhysicalMap d center r hr a ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    change completedPhysicalMap d center r hr a (completedSection d center r hr a ha U hU y) ∈ U
    rw [completedSection_rightInverse]
    exact y.property
  · intro hz
    refine ⟨⟨completedPhysicalMap d center r hr a z, hz⟩, ?_⟩
    apply completedPhysicalMap_injective d center r hr a
    exact completedSection_rightInverse d center r hr a ha U hU _

theorem completedSection_isOpen_range (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (U : Set (Ambient d)) (hU : U ⊆ Metric.closedBall center (r+a))
    (hopen : IsOpen U) : IsOpen (range (completedSection d center r hr a ha U hU)) := by
  rw [completedSection_range]
  exact hopen.preimage ((point d center r hr).continuous_completedMap a)

/-- The old visible region includes precisely the original closed physical ball,
including all points on its boundary sphere. -/
theorem visibleRegion_eq_preimage_closedBall (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) : visibleRegion (boundary d) a =
      completedPhysicalMap d center r hr a ⁻¹' Metric.closedBall center r := by
  ext z
  rw [mem_visibleRegion, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
    completion_height_eq_min d center r hr a z]
  constructor
  · intro h
    have hh := min_le_left (r - ‖completedPhysicalMap d center r hr a z - center‖) 0
    rw [h] at hh
    linarith
  · intro h
    exact min_eq_right (sub_nonneg.mpr h)

theorem visibleRegion_physical_image (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) :
    completedPhysicalMap d center r hr a '' visibleRegion (boundary d) a =
      Metric.closedBall center r := by
  change completedPhysicalMap d center r hr a '' range (original (boundary d) a) = _
  rw [← Set.range_comp]
  change range (fun x => completedPhysicalMap d center r hr a (original (boundary d) a x)) = _
  have he : (fun x => completedPhysicalMap d center r hr a (original (boundary d) a x)) =
      physicalMap d center r := funext (completedPhysicalMap_original d center r hr a)
  rw [he, physicalMap_range d center r hr]

/-- An actual continuous reference-ball section with its exact open source
patch. It may be packaged directly by `BallSection.ofContinuousSection`. -/
theorem exists_referenceBall_section (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (a : ℝ) (ha : 0 ≤ a) (q : Ambient d) (ρ : ℝ)
    (hball : Metric.ball q ρ ⊆ Metric.closedBall center (r+a)) :
    ∃ σ : Metric.ball q ρ → Completion (boundary d) a,
      Continuous σ ∧
      (∀ y, completedPhysicalMap d center r hr a (σ y) = y.val) ∧
      range σ = completedPhysicalMap d center r hr a ⁻¹' Metric.ball q ρ ∧
      IsOpen (range σ) :=
  ⟨completedSection d center r hr a ha (Metric.ball q ρ) hball,
    continuous_completedSection d center r hr a ha _ hball,
    completedSection_rightInverse d center r hr a ha _ hball,
    completedSection_range d center r hr a ha _ hball,
    completedSection_isOpen_range d center r hr a ha _ hball Metric.isOpen_ball⟩

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundBall.completedPhysicalMap_injective,
      ``ExtendibilityPaper.Geometry.RoundBall.completedPhysicalMap_range,
      ``ExtendibilityPaper.Geometry.RoundBall.completedHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.completedHomeomorph_symm_rightInverse,
      ``ExtendibilityPaper.Geometry.RoundBall.continuous_completedSection,
      ``ExtendibilityPaper.Geometry.RoundBall.completedSection_rightInverse,
      ``ExtendibilityPaper.Geometry.RoundBall.completedSection_range,
      ``ExtendibilityPaper.Geometry.RoundBall.completedSection_isOpen_range,
      ``ExtendibilityPaper.Geometry.RoundBall.visibleRegion_eq_preimage_closedBall,
      ``ExtendibilityPaper.Geometry.RoundBall.visibleRegion_physical_image,
      ``ExtendibilityPaper.Geometry.RoundBall.exists_referenceBall_section] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
