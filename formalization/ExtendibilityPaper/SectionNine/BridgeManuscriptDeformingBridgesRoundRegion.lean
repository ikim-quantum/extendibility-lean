import ExtendibilityPaper.Geometry.SmoothHoledBall
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping

/-! The source of a bridge in the revised definition: a closed round ball with
the interiors of two disjoint round balls in its interior removed.

A `RoundRegion` records the center and radius of the ball and of the two
removed balls, all arbitrary. The closed removed balls are disjoint and lie
in the open ball. `D.region` is the subset of the ambient space.

The region is an actual smooth manifold with boundary `D.Source`: it is the
sublevel set of the regular function

  `(‖z - c₀‖² - r₀²) (‖z - c₁‖² - r₁²) (‖z - c‖² - R²)`,

with the atlas of `SmoothHoledBall`, in which the inclusion into the ambient
space is a smooth immersion.

The assumption on the source `M` of a bridge is used in the form
`HasRoundChart d M`: a smooth injective immersion of `M` into the ambient
space whose range is exactly some round region. No boundary component of
`M` is marked, and nothing relates the chart to the physical immersion of
the bridge. A diffeomorphism of `M` onto `D.Source` gives such a chart by
composition with the inclusion, `RoundRegion.hasRoundChart_of_diffeomorph`.
The converse is not proved here and is not needed.

A round chart is an unmarked `PuncturedPresentation`. Its body and holes
are the round disks of the region, and the set identities are those of the
interior of a closed ball. No reparametrization of the boundary, no labels
and no matching of the holes are involved. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry

/-- A closed round ball and two disjoint closed round balls in its interior. -/
structure RoundRegion (d : ℕ) where
  center : Ambient d
  radius : ℝ
  holeCenter : Bool → Ambient d
  holeRadius : Bool → ℝ
  holeRadius_pos : ∀ i, 0 < holeRadius i
  inside : ∀ i, closedBall (holeCenter i) (holeRadius i) ⊆ ball center radius
  apart : Disjoint (closedBall (holeCenter false) (holeRadius false))
    (closedBall (holeCenter true) (holeRadius true))

/-- The squared distance from a center minus the squared radius. -/
def roundLevel {E : Type*} [NormedAddCommGroup E] (c : E) (r : ℝ) (z : E) : ℝ := ‖z-c‖^2-r^2

section Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c z : E} {r : ℝ}

omit [InnerProductSpace ℝ E] in
theorem roundLevel_nonpos_iff (hr : 0 < r) : roundLevel c r z ≤ 0 ↔ z ∈ closedBall c r := by
  rw [mem_closedBall,dist_eq_norm]
  unfold roundLevel
  constructor <;> intro h <;> nlinarith [norm_nonneg (z-c)]

omit [InnerProductSpace ℝ E] in
theorem roundLevel_neg_iff (hr : 0 < r) : roundLevel c r z < 0 ↔ z ∈ ball c r := by
  rw [mem_ball,dist_eq_norm]
  unfold roundLevel
  constructor <;> intro h <;> nlinarith [norm_nonneg (z-c)]

theorem contDiff_roundLevel (c : E) (r : ℝ) : ContDiff ℝ ∞ (roundLevel c r) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem hasFDerivAt_roundLevel (c : E) (r : ℝ) (z : E) :
    HasFDerivAt (roundLevel c r) ((2 : ℝ) • innerSL ℝ (z-c)) z := by
  change HasFDerivAt (fun y : E => ‖y-c‖^2-r^2) ((2 : ℝ) • innerSL ℝ (z-c)) z
  have hh := ((hasStrictFDerivAt_norm_sq (z-c)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const c)).sub_const (r^2)
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq,two_smul] using hh

end Level

namespace RoundRegion
variable {d : ℕ} (D : RoundRegion d)

theorem radius_pos : 0 < D.radius := by
  have ne : (closedBall (D.holeCenter false) (D.holeRadius false)).Nonempty :=
    nonempty_closedBall.mpr (D.holeRadius_pos false).le
  exact nonempty_ball.mp (ne.mono (D.inside false))

/-- The round region as a subset of the ambient space. -/
def region : Set (Ambient d) :=
  closedBall D.center D.radius \
    (ball (D.holeCenter false) (D.holeRadius false) ∪ ball (D.holeCenter true) (D.holeRadius true))

/-- The function whose strict sublevel is the union of the two open holes. -/
def holeFunction (z : Ambient d) : ℝ :=
  roundLevel (D.holeCenter false) (D.holeRadius false) z *
    roundLevel (D.holeCenter true) (D.holeRadius true) z

theorem contDiff_holeFunction : ContDiff ℝ ∞ D.holeFunction :=
  (contDiff_roundLevel _ _).mul (contDiff_roundLevel _ _)

theorem level_pos_of_mem_false {z : Ambient d}
    (h : z ∈ closedBall (D.holeCenter false) (D.holeRadius false)) :
    0 < roundLevel (D.holeCenter true) (D.holeRadius true) z := by
  by_contra hn
  exact disjoint_left.mp D.apart h
    ((roundLevel_nonpos_iff (D.holeRadius_pos true)).mp (not_lt.mp hn))

theorem level_pos_of_mem_true {z : Ambient d}
    (h : z ∈ closedBall (D.holeCenter true) (D.holeRadius true)) :
    0 < roundLevel (D.holeCenter false) (D.holeRadius false) z := by
  by_contra hn
  exact disjoint_right.mp D.apart h
    ((roundLevel_nonpos_iff (D.holeRadius_pos false)).mp (not_lt.mp hn))

/-- The hole function is nonpositive exactly on the two closed holes. -/
theorem holeFunction_nonpos_iff (z : Ambient d) :
    D.holeFunction z ≤ 0 ↔ z ∈ closedBall (D.holeCenter false) (D.holeRadius false) ∪
      closedBall (D.holeCenter true) (D.holeRadius true) := by
  constructor
  · intro h
    by_cases h0 : roundLevel (D.holeCenter false) (D.holeRadius false) z ≤ 0
    · exact Or.inl ((roundLevel_nonpos_iff (D.holeRadius_pos false)).mp h0)
    · refine Or.inr ((roundLevel_nonpos_iff (D.holeRadius_pos true)).mp ?_)
      by_contra hn
      exact absurd h (not_le.mpr (mul_pos (not_le.mp h0) (not_le.mp hn)))
  · rintro (h | h)
    · exact mul_nonpos_of_nonpos_of_nonneg
        ((roundLevel_nonpos_iff (D.holeRadius_pos false)).mpr h) (D.level_pos_of_mem_false h).le
    · exact mul_nonpos_of_nonneg_of_nonpos (D.level_pos_of_mem_true h).le
        ((roundLevel_nonpos_iff (D.holeRadius_pos true)).mpr h)

/-- The hole function is negative exactly on the two open holes. -/
theorem holeFunction_neg_iff (z : Ambient d) :
    D.holeFunction z < 0 ↔ z ∈ ball (D.holeCenter false) (D.holeRadius false) ∪
      ball (D.holeCenter true) (D.holeRadius true) := by
  constructor
  · intro h
    by_cases h0 : roundLevel (D.holeCenter false) (D.holeRadius false) z < 0
    · exact Or.inl ((roundLevel_neg_iff (D.holeRadius_pos false)).mp h0)
    · refine Or.inr ((roundLevel_neg_iff (D.holeRadius_pos true)).mp ?_)
      by_contra hn
      exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp h0) (not_lt.mp hn)))
  · rintro (h | h)
    · exact mul_neg_of_neg_of_pos ((roundLevel_neg_iff (D.holeRadius_pos false)).mpr h)
        (D.level_pos_of_mem_false (ball_subset_closedBall h))
    · exact mul_neg_of_pos_of_neg (D.level_pos_of_mem_true (ball_subset_closedBall h))
        ((roundLevel_neg_iff (D.holeRadius_pos true)).mpr h)

theorem hole_subset : {z : Ambient d | D.holeFunction z ≤ 0} ⊆ ball D.center D.radius := by
  intro z hz
  rcases (D.holeFunction_nonpos_iff z).mp hz with h | h
  · exact D.inside false h
  · exact D.inside true h

theorem norm_of_roundLevel_eq_zero {c z : Ambient d} {r : ℝ} (hr : 0 < r)
    (h : roundLevel c r z = 0) : ‖z-c‖ = r := by
  unfold roundLevel at h
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (by linarith)

/-- Every zero of the hole function is regular: it lies on one of the two
spheres and the other factor is positive there. -/
theorem hole_regular (z : {z : Ambient d | D.holeFunction z = 0}) :
    0 < ‖fderiv ℝ D.holeFunction z.val‖ := by
  have der := ((hasFDerivAt_roundLevel (D.holeCenter false) (D.holeRadius false) z.val).mul
    (hasFDerivAt_roundLevel (D.holeCenter true) (D.holeRadius true) z.val)).fderiv
  change 0 < ‖fderiv ℝ (roundLevel (D.holeCenter false) (D.holeRadius false) *
    roundLevel (D.holeCenter true) (D.holeRadius true)) z.val‖
  rw [der]
  rcases mul_eq_zero.mp z.property with e | e
  · have mem : z.val ∈ closedBall (D.holeCenter false) (D.holeRadius false) :=
      (roundLevel_nonpos_iff (D.holeRadius_pos false)).mp e.le
    have other := D.level_pos_of_mem_false mem
    rw [e,zero_smul,zero_add,norm_smul,norm_smul,innerSL_apply_norm,
      norm_of_roundLevel_eq_zero (D.holeRadius_pos false) e]
    have r0 := D.holeRadius_pos false
    have n0 : 0 < ‖roundLevel (D.holeCenter true) (D.holeRadius true) z.val‖ :=
      norm_pos_iff.mpr other.ne'
    norm_num only [Real.norm_ofNat]
    positivity
  · have mem : z.val ∈ closedBall (D.holeCenter true) (D.holeRadius true) :=
      (roundLevel_nonpos_iff (D.holeRadius_pos true)).mp e.le
    have other := D.level_pos_of_mem_true mem
    rw [e,zero_smul,add_zero,norm_smul,norm_smul,innerSL_apply_norm,
      norm_of_roundLevel_eq_zero (D.holeRadius_pos true) e]
    have r1 := D.holeRadius_pos true
    have n1 : 0 < ‖roundLevel (D.holeCenter false) (D.holeRadius false) z.val‖ :=
      norm_pos_iff.mpr other.ne'
    norm_num only [Real.norm_ofNat]
    positivity

/-- The sublevel set of the product defining function is the round region. -/
theorem source_eq :
    {z : Ambient d | SmoothHoledBall.definingFunction D.holeFunction 0 D.center D.radius z ≤ 0} =
      D.region := by
  rw [SmoothHoledBall.sublevel_eq D.radius_pos D.hole_subset]
  unfold region
  congr 1
  ext z
  exact D.holeFunction_neg_iff z

variable [NeZero d]

/-- The round region as a smooth manifold with boundary. -/
abbrev Source : Type :=
  SmoothHoledBall.Source D.holeFunction 0 D.center D.radius

/-- The boundary of the round region: its three spheres. -/
abbrev Boundary : Type :=
  SmoothHoledBall.Boundary D.holeFunction 0 D.center D.radius

instance sourceChartedSpace : ChartedSpace (EuclideanHalfSpace d) D.Source :=
  SmoothHoledBall.sourceChartedSpace D.contDiff_holeFunction D.radius_pos D.hole_subset
    D.hole_regular

instance boundaryChartedSpace : ChartedSpace (Ambient (d-1)) D.Boundary :=
  SmoothHoledBall.boundaryChartedSpace D.contDiff_holeFunction D.radius_pos D.hole_subset
    D.hole_regular

instance source_isManifold : IsManifold (𝓡∂ d) ∞ D.Source :=
  SmoothHoledBall.source_isManifold D.contDiff_holeFunction D.radius_pos D.hole_subset
    D.hole_regular

instance boundary_isManifold : IsManifold (𝓡 (d-1)) ∞ D.Boundary :=
  SmoothHoledBall.boundary_isManifold D.contDiff_holeFunction D.radius_pos D.hole_subset
    D.hole_regular

/-- The round region with its boundary, under the literal inclusion. -/
def inclusion : ImmersedRegion d D.Source D.Boundary :=
  SmoothHoledBall.immersedRegion D.contDiff_holeFunction D.radius_pos D.hole_subset
    D.hole_regular

theorem inclusion_map (z : D.Source) : D.inclusion.map z = z.val := rfl

theorem range_inclusion : range D.inclusion.map = D.region := by
  rw [←D.source_eq]
  exact Subtype.range_coe

end RoundRegion

section Chart
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- The source is, by an unmarked smooth chart, exactly a closed round ball
with the interiors of two disjoint round balls in its interior removed. -/
def HasRoundChart (d : ℕ) [NeZero d] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] : Prop :=
  ∃ (D : RoundRegion d) (j : M → Ambient d), ContMDiff (𝓡∂ d) (𝓡 d) ∞ j ∧
    (∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) j x)) ∧ Injective j ∧ range j = D.region

/-- A round chart is an unmarked punctured presentation, for any boundary
structure of the source. Its body and holes are the round disks. -/
def RoundRegion.presentation (D : RoundRegion d) (b : SmoothBoundary d M N) (j : M → Ambient d)
    (smooth : ContMDiff (𝓡∂ d) (𝓡 d) ∞ j)
    (immersive : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) j x)) (inj : Injective j)
    (hrange : range j = D.region) : PuncturedPresentation d M N where
  j := { boundary := b, map := ⟨j,smooth⟩, differential_injective := immersive }
  injective := inj
  body := SmoothDiskEmbedding.round D.center D.radius D.radius_pos
  hole i := SmoothDiskEmbedding.round (D.holeCenter i) (D.holeRadius i) (D.holeRadius_pos i)
  inside i := by
    rw [SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image,
      interior_closedBall _ D.radius_pos.ne']
    exact D.inside i
  apart := by
    rw [SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image]
    exact D.apart
  occupied := by
    change range j = _
    rw [hrange,SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image,
      SmoothDiskEmbedding.round_image,interior_closedBall _ (D.holeRadius_pos false).ne',
      interior_closedBall _ (D.holeRadius_pos true).ne']
    rfl

/-- The unmarked punctured presentation of a source with a round chart. -/
theorem HasRoundChart.nonempty_presentation (h : HasRoundChart d M) (b : SmoothBoundary d M N) :
    Nonempty (PuncturedPresentation d M N) := by
  obtain ⟨D,j,smooth,immersive,inj,hrange⟩ := h
  exact ⟨D.presentation b j smooth immersive inj hrange⟩

/-- A diffeomorphism of the source onto the round region, as manifolds with
boundary, gives a round chart: its composition with the inclusion. -/
theorem RoundRegion.hasRoundChart_of_diffeomorph [IsManifold (𝓡∂ d) ∞ M] (D : RoundRegion d)
    (Φ : Diffeomorph (𝓡∂ d) (𝓡∂ d) M D.Source ∞) : HasRoundChart d M := by
  refine ⟨D,fun x => D.inclusion.map (Φ x),D.inclusion.map.contMDiff.comp Φ.contMDiff,
    fun x => ?_,fun x y h => Φ.injective (Subtype.ext h),?_⟩
  · change Injective (mfderiv (𝓡∂ d) (𝓡 d) (D.inclusion.map ∘ Φ) x)
    rw [mfderiv_comp x (D.inclusion.map.contMDiff.mdifferentiable (by simp) (Φ x))
      (Φ.mdifferentiable (by simp) x)]
    exact (D.inclusion.differential_injective (Φ x)).comp
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · have surj : Surjective (Φ : M → D.Source) := Φ.surjective
    change range (D.inclusion.map ∘ (Φ : M → D.Source)) = _
    rw [surj.range_comp,D.range_inclusion]

/-- The round region itself has a round chart. -/
theorem RoundRegion.hasRoundChart (D : RoundRegion d) : HasRoundChart d D.Source :=
  D.hasRoundChart_of_diffeomorph (Diffeomorph.refl (𝓡∂ d) D.Source ∞)

end Chart

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.source_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.hole_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.inclusion,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.presentation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.HasRoundChart.nonempty_presentation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.hasRoundChart_of_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.hasRoundChart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.RoundRegion.hasRoundChart_of_diffeomorph
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.HasRoundChart.nonempty_presentation
