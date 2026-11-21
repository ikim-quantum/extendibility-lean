import ExtendibilityPaper.SectionNine.ReverseCertifiedArmRecipe
import ExtendibilityPaper.SectionNine.ReverseDefaultHoleTame
import ExtendibilityPaper.SectionNine.ReverseActualArmReductionProposition
import ExtendibilityPaper.SectionNine.ReverseSiteFreeThicknessProposition

/-! Reductions for the physical conclusion of Theorem 9.13.

Separation. The completed arms and the occupied cut are monotone in the
separation: the fields that mention it are strict lower bounds on
distances and statements on closed balls of radius proportional to it.
The certified arms of separation `a/4` are therefore completed arms of
separation `a/20`.

Holes. The default holes are tame at radius `holeTameFactor d*a` by
`defaultHole_isTame`. The working radius of the holes is
`holeRadiusFactor d*a` with `holeRadiusFactor d=min (holeTameFactor d) (1/160)`,
which is at most both the tame radius and `a/160`.

Scales. `recipeMultiplier n₀` depends only on the dimension. For a
thickness `a` greater than `recipeMultiplier n₀*r` the microscopic radius
satisfies `r≤macroscopic*(holeRadiusFactor*a/16)`, the scale condition of
Proposition 9.12 at the working radius `holeRadiusFactor*a/2`. The step
bound `micro≤r/(294912*(2*depth)^2)` implies the bound
`micro≤microscopic*r`, because the depth is the number of colors of the
microscopic constant.

Enclosure. Every center admits one outer ball with the clearance of the
reduction.

Source. `certifiedPair` is the doubled source of the certified arms in an
outer ball and `CertifiedSourcePresentation` is the type of its unmarked presentations
as a disk with two holes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry ReverseActualArmSource ReverseCompletedArm ReverseParallelCore
  BridgeSpine
universe u

section Separation
variable {d : ℕ} [NeZero d] {F J Gu Gl : SmoothDiskEmbedding d} {i : Fin d}
  {q : MicroRecipe.Configuration (Ambient d)} {a δ δ' : ℝ}

/-- The occupied cut is monotone in its clearance. -/
theorem occupiedCut_mono (h : OccupiedCut J i q δ) (le : δ'≤δ) : OccupiedCut J i q δ' where
  image := h.image
  cover := h.cover
  overlap := h.overlap
  lower_clear x hx y hy := lt_of_le_of_lt (by linarith) (h.lower_clear x hx y hy)
  upper_clear x hx y hy := lt_of_le_of_lt (by linarith) (h.upper_clear x hx y hy)
  rim x hx y hy := h.rim x hx y (closedBall_subset_closedBall (by linarith) hy)

/-- The completed arms are monotone in the separation. -/
theorem completedArms_mono (CA : CompletedArms F i a δ J q Gu Gl) (le : δ'≤δ) :
    CompletedArms F i a δ' J q Gu Gl where
  core := CA.core
  support := CA.support
  stronger := CA.stronger
  separated x hx y hy := lt_of_le_of_lt le (CA.separated x hx y hy)
  occupied := occupiedCut_mono CA.occupied (by linarith)
  overlap := CA.overlap
  upper_trace := CA.upper_trace
  lower_trace := CA.lower_trace
  upper_hole := CA.upper_hole
  lower_hole := CA.lower_hole
  upper_interior := CA.upper_interior
  lower_interior := CA.lower_interior
  lower_arm := CA.lower_arm
  upper_arm := CA.upper_arm

end Separation

section Constants

/-- The default holes are tame at the fraction `holeTameFactor d` of the
thickness. -/
theorem holeTameCallback (d : ℕ) [NeZero d] :
    HoleTameCallback d (ReverseArmMetricDisk.holeTameFactor d) :=
  fun F n hn normal _ tube curv reach _ ha hR G hG =>
    ReverseArmMetricDisk.defaultHole_isTame F n hn normal tube curv reach ha hR G hG

/-- The working radius of the holes as a fraction of the thickness. -/
def holeRadiusFactor (d : ℕ) : ℝ := min (ReverseArmMetricDisk.holeTameFactor d) (1/160)

theorem holeRadiusFactor_pos (d : ℕ) : 0 < holeRadiusFactor d :=
  lt_min (ReverseArmMetricDisk.holeTameFactor_pos d) (by norm_num)

theorem holeRadiusFactor_le_tame (d : ℕ) :
    holeRadiusFactor d≤ReverseArmMetricDisk.holeTameFactor d := min_le_left _ _

theorem holeRadiusFactor_mul_le {a : ℝ} (ha : 0 < a) (d : ℕ) : holeRadiusFactor d*a≤a/160 := by
  have h := mul_le_mul_of_nonneg_right (min_le_right (ReverseArmMetricDisk.holeTameFactor d)
    (1/160)) ha.le
  change holeRadiusFactor d*a≤1/160*a at h
  linarith

/-- The dimension-only lower bound of the thickness in units of the
microscopic radius. -/
def recipeMultiplier (n₀ : ℕ) : ℝ :=
  16/((MainScales.constants (n₀+2)).macroscopic*holeRadiusFactor (n₀+2))

theorem recipeMultiplier_pos (n₀ : ℕ) : 0 < recipeMultiplier n₀ :=
  div_pos (by norm_num)
    (mul_pos (MainScales.constants (n₀+2)).macroscopic_pos (holeRadiusFactor_pos (n₀+2)))

/-- Above the thickness `recipeMultiplier n₀*r` the microscopic radius is
within the macroscopic bound of the working radius of the holes. -/
theorem working_scale {n₀ : ℕ} {r a : ℝ} (ha : recipeMultiplier n₀*r < a) :
    r≤(MainScales.constants (n₀+2)).macroscopic*(holeRadiusFactor (n₀+2)*a/16) := by
  have hM := (MainScales.constants (n₀+2)).macroscopic_pos
  have hf := holeRadiusFactor_pos (n₀+2)
  have scaled := mul_lt_mul_of_pos_left ha (mul_pos hM hf)
  have eq : (MainScales.constants (n₀+2)).macroscopic*holeRadiusFactor (n₀+2)*
      (recipeMultiplier n₀*r)=16*r := by
    unfold recipeMultiplier
    field_simp
  rw [eq] at scaled
  have split : (MainScales.constants (n₀+2)).macroscopic*(holeRadiusFactor (n₀+2)*a/16)=
      (MainScales.constants (n₀+2)).macroscopic*holeRadiusFactor (n₀+2)*a/16 := by ring
  rw [split]
  linarith

/-- The step bound of the circuits implies the microscopic bound. -/
theorem microscopic_of_step {n₀ : ℕ} {micro r : ℝ} (hr : 0 < r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2))) :
    micro≤(MainScales.constants (n₀+2)).microscopic*r := by
  have colors : (0 : ℝ) < (MainScales.colors (n₀+2) : ℝ) := by
    exact_mod_cast MainScales.colors_pos (n₀+2)
  have depth : ((2*Hairpin.depth n₀ : ℕ):ℝ)=2*(MainScales.colors (n₀+2) : ℝ) := by
    push_cast
    rfl
  rw [depth] at step
  change micro≤1/(294912*(MainScales.colors (n₀+2) : ℝ)^2)*r
  have compare : 1/(294912*(2*(MainScales.colors (n₀+2) : ℝ))^2)≤
      1/(294912*(MainScales.colors (n₀+2) : ℝ)^2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (MainScales.colors (n₀+2) : ℝ)])
  calc
    micro≤r*(1/(294912*(2*(MainScales.colors (n₀+2) : ℝ))^2)) := step
    _≤r*(1/(294912*(MainScales.colors (n₀+2) : ℝ)^2)) := mul_le_mul_of_nonneg_left compare hr.le
    _=1/(294912*(MainScales.colors (n₀+2) : ℝ)^2)*r := mul_comm _ _

end Constants

section Enclosure
variable {n₀ : ℕ} (F : SmoothDiskEmbedding (n₀+2)) (i : Fin (n₀+2)) {a : ℝ}
  {J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))}
  (CA : CompletedArms F i a (a/20) J q Gu Gl) (ha : 0 < a)

include CA ha in
/-- Every center admits one outer ball with the clearance `2τ`. -/
theorem exists_enclosure (c : Geometry.Ambient (n₀+2)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (L : ℝ) (_ : 0 < L) (_ : closure q.support ⊆ ball c L),
      closure q.support ⊆ closedBall c (L-2*τ) := by
  obtain ⟨L,hL⟩ := exists_outer_radius F i CA ha c τ
  have clear := hL L le_rfl
  obtain ⟨y,hy⟩ : Gu.image.Nonempty := range_nonempty _
  have yc := clear (CA.upper_hole hy)
  rw [mem_closedBall] at yc
  have base : 2*τ≤L := by linarith [dist_nonneg (x:=y) (y:=c)]
  refine ⟨L,by linarith,?_,clear⟩
  intro z hz
  have zc := clear hz
  rw [mem_closedBall] at zc
  rw [mem_ball]
  linarith

end Enclosure

section Certified
variable {n₀ : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a τ : ℝ} {ha : 0 < a}

/-- The certified arms are completed arms of separation `a/20`. -/
theorem certified_arms_twentieth (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha τ) :
    CompletedArms F (Fin.last (n₀+1)) a (a/20) J q Gu Gl :=
  completedArms_mono Z.arms (by linarith)

/-- The doubled source of the certified arms in the outer ball of center
`c` and radius `L`. -/
abbrev certifiedPair (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha τ)
    {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L) :
    SheetPair (n₀+2) :=
  armPair F (Fin.last (n₀+1)) (certified_arms_twentieth Z) ha (div_pos ha (by norm_num)) Z.core
    hL big

/-- The unmarked presentations of the doubled source of the certified arms
as a disk with two holes. -/
def CertifiedSourcePresentation (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha τ)
    {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L) :
    Type :=
  letI := (certifiedPair Z hL big).atlas.chartedSpace
  letI := (certifiedPair Z hL big).atlas.boundaryChartedSpace
  PuncturedPresentation (n₀+2) (certifiedPair Z hL big).Source
    (certifiedPair Z hL big).atlas.Boundary

end Certified
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.completedArms_mono,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.holeTameCallback,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.working_scale,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.microscopic_of_step,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_enclosure,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.CertifiedSourcePresentation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.CertifiedSourcePresentation
