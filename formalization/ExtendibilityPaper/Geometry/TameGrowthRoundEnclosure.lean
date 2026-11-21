import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureLargeBranch
import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureContains

/-!
# Constructed round-enclosure branches from curvature

This circuit-facing theorem chooses its own local graph. It provides one
large physical ball branch containing the completed comparison round ball,
while the comparison's precise two-radius witness stays inside the original
strict witness. Source containment keeps the intrinsic sheet and allows the
actual macro circuit's independent inward-band width.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal ENNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Curvature constructs all the round-branch geometry used by a causal
comparison. No graph, inverse section, or witness-admission hypothesis is
supplied. The final source-bound adapter applies to any actual causal set. -/
theorem CurvatureBound.exists_causalRound_branch
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R) (y : N)
    {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    let center := causalRoundCenter (f.boundaryMap y) (normal.map y) D H r
    let S := causalRoundFactor D H*r
    let q := (causalRoundFactor D H+6)*r
    ∃ B : ball center q → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧
      (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary (8*r) (6*r) ∧
      Set.range B ∩ extendedMap f normal (8*r) ⁻¹' ball center (S+2*r) ⊆
        witnessRegion f.boundary (8*r) (2*r) ∧
      closedBall center (S+3*r) ⊆ ball center q ∧
      q ≤ R ∧ r ≤ S ∧
      (∀ (b₀ : ℝ) (A : Set (N × ℝ)),
        (∀ p ∈ A, f.boundaryEDist y p.1 < ENNReal.ofReal (R/32)) →
        A ⊆ Set.univ ×ˢ Icc (-R/32) (R/32) →
        f.sourceOffsetMap normal '' A ⊆ ball center q →
        outwardPlacement u (8*r) b₀ '' (bandProjection (8*r) b₀ ⁻¹' A) ⊆ Set.range B) := by
  dsimp only
  have hR := causalRound_scale_pos hr hscale
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR y
  obtain ⟨B,hopen,hright,hfull,hsmall,hclosed,hcontains⟩ :=
    g.exists_large_roundEnclosure_branch hc u hR hr hscale
  refine ⟨B,hopen,hright,hfull,?_,?_,?_,?_,?_⟩
  · rintro p ⟨⟨z,rfl⟩,hz⟩
    apply hsmall z
    change extendedMap f normal (8*r) (B z) ∈
      ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        (causalRoundFactor D H*r+2*r) at hz
    rw [hright] at hz
    simpa only [add_mul] using hz
  · simpa only [add_mul] using hclosed
  · have hbox := causalRound_scale_large_box hr hscale
    have hL := causalRoundFactor_pos D H
    nlinarith [mul_pos hL hr]
  · have hL := causalRoundFactor_one D H
    nlinarith
  · intro b₀ A hsource hheight hball
    exact hcontains b₀ A
      (g.subset_range_inwardBallSection_of_source_bounds hc hR hsource hheight hball)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_causalRound_branch do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "exists_causalRound_branch depends on forbidden axiom {ax}"
