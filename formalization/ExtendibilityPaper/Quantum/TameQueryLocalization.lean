import ExtendibilityPaper.Geometry.TameGrowthQueryBallBranch
import ExtendibilityPaper.Geometry.TameGrowthBallSectionBounds
import ExtendibilityPaper.Quantum.ImmersedSectionUniqueness

/-!
# Localizing an arbitrary reference query on its actual source sheet

A query that meets the macro support agrees with the constructed inverse
branch through that source point. The complete query therefore has actual
source coordinates, with intrinsic boundary radius eight reference radii
and signed-height diameter four reference radii.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameQueryLocalization

open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ImmersedConstraints

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- The arbitrary query is exactly the placement of one controlled source
set. Agreement is proved from a single common source point, and does not
identify coincident physical points on different immersion sheets. -/
theorem exists_source_localization_of_anchor
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    (hr : 0 < r) (hscale : 256*r ≤ R)
    (s : Source H (Completion f.boundary (8*r)))
    (hmap : s.map = extendedMap f normal (8*r))
    {center : Ambient d} (q : BallSection s center r) {t₀ : ℝ}
    (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) (hband : t₀ ∈ Icc (-(8*r)) (8*r))
    (hanchor : outwardPlacement u (8*r) (8*r) (y,⟨t₀,hband⟩) ∈ q.patch) :
    ∃ A : Set (N × ℝ),
      q.patch = outwardPlacement u (8*r) (8*r) '' (bandProjection (8*r) (8*r) ⁻¹' A) ∧
      A ⊆ Set.univ ×ˢ Ioo (-(8*r)) (8*r) ∧
      (∀ p ∈ A, f.boundaryEDist y p.1 < ENNReal.ofReal (8*r)) ∧
      (∀ p ∈ A, ∀ p' ∈ A, |p.2-p'.2| < 4*r) ∧
      f.sourceOffsetMap normal '' A = ball center r := by
  let c := f.sourceOffsetMap normal (y,t₀)
  let B := g.completedQueryBallSection hc hR u hr hscale ht
  let b : BallSection s c (2*r) := ⟨B,
    g.completedQueryBallSection_isOpenEmbedding hc hR u hr hscale ht,
    fun z => by rw [hmap]; exact g.completedQueryBallSection_rightInverse hc hR u hr hscale ht z⟩
  have hcball : c ∈ ball center r := by
    have h := q.map_mem_ball hanchor
    rw [hmap,extendedMap_outwardPlacement u (8*r) (8*r) (by positivity) (by linarith)] at h
    exact h
  have hsub : ball center r ⊆ ball c (2*r) := by
    intro x hx
    calc
      dist x c ≤ dist x center + dist center c := dist_triangle _ _ _
      _ < r+r := add_lt_add hx (by simpa only [mem_ball,dist_comm] using hcball)
      _ = 2*r := by ring
  have hanchorB : outwardPlacement u (8*r) (8*r) (y,⟨t₀,hband⟩) ∈ b.patch := by
    exact ⟨⟨c,mem_ball_self (by positivity)⟩,
      g.completedQueryBallSection_center hc hR u hr hscale ht hband⟩
  have heq := q.section_eq_of_ball_subset_of_inter b hsub ⟨_,hanchor,hanchorB⟩
  let j : ball center r → ball c (2*r) := fun z => ⟨z.val,hsub z.property⟩
  let lift : ball center r → N × ℝ := fun z => g.queryBallSection hc hR t₀ r (j z)
  have hstrip (z : ball center r) : (lift z).2 ∈ Ioo (-(8*r)) (8*r) :=
    g.queryBallSection_mem_working_strip hc hR hr hscale ht (j z)
  have hsection : q.section = completeStrictSourceBranch u (8*r) (8*r) le_rfl lift hstrip := by
    funext z
    exact heq z
  have hphysical (z : ball center r) : f.sourceOffsetMap normal (lift z) = z.val :=
    g.queryBallSection_rightInverse hc hR hr hscale ht (j z)
  have hcoords (z : ball c (2*r)) : ((g.offsetCoordinateHomeomorph hc hR).symm z.val).1 ∈
      ball (f.projectedBoundary normal y y) (R/8) := by
    have h := (g.queryBallSection_mem_box hc hR hr hscale ht z).1
    change dist _ _ < R/8
    exact h.trans_lt (by linarith)
  have htbudget := LocalBoundaryGraph.queryBallSection_anchor_budget hr hscale ht
  let z₀ : ball c (2*r) := ⟨c,mem_ball_self (by positivity)⟩
  have hz₀ : g.queryBallSection hc hR t₀ r z₀ = (y,t₀) :=
    g.queryBallSection_center hc hR hr (by linarith)
  refine ⟨Set.range lift,?_,?_,?_,?_,?_⟩
  · change Set.range q.section = _
    rw [hsection,completeStrictSourceBranch_range]
  · rintro p ⟨z,rfl⟩
    exact ⟨mem_univ _,hstrip z⟩
  · rintro p ⟨z,rfl⟩
    have h := g.inverse_sourcePlacement_boundaryEDist_le_four_mul hc hR
      c z.val (hcoords z₀) (hcoords (j z))
    change f.boundaryEDist (g.queryBallSection hc hR t₀ r z₀).1 (lift z).1 ≤ _ at h
    rw [hz₀] at h
    apply h.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8*r)).mpr
    have hz : dist c z.val < 2*r := by simpa only [mem_ball,dist_comm] using hsub z.property
    linarith
  · rintro p ⟨z,rfl⟩ p' ⟨w,rfl⟩
    have h := g.inverse_sourcePlacement_height_dist_le_two_mul hc hR z.val w.val
    change |(lift z).2-(lift w).2| ≤ 2*dist z.val w.val at h
    have hd : dist z.val w.val < 2*r := by
      have hh := dist_triangle z.val center w.val
      have hz : dist z.val center < r := z.property
      have hw : dist center w.val < r := by simpa only [mem_ball,dist_comm] using w.property
      linarith
    linarith
  · ext x
    constructor
    · rintro ⟨p,⟨z,rfl⟩,hx⟩
      rw [hphysical] at hx
      exact hx ▸ z.property
    · intro hx
      exact ⟨lift ⟨x,hx⟩,mem_range_self _,hphysical ⟨x,hx⟩⟩

end ExtendibilityPaper.TameQueryLocalization

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.TameQueryLocalization.exists_source_localization_of_anchor do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "query localization depends on forbidden axiom {ax}"
