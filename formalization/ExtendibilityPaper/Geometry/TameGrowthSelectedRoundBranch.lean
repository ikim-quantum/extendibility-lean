import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosure
import ExtendibilityPaper.Geometry.TameGrowthClopen
import ExtendibilityPaper.Geometry.SelectedWitness

/-!
# Entire round comparison branches in the selected witness

Every inverse graph coordinate has finite intrinsic boundary distance from
the moving center. Thus the whole branch stays over that moving component,
including points not belonging to any gate support. Completion retains the
same source sheet and places the whole branch in the selected witness.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal ENNReal

namespace ExtendibilityPaper.Geometry

namespace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- An outward placement over a moving label belongs to the selected
witness at every height below its strict cutoff. -/
theorem outwardPlacement_mem_selectedWitnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (K : Set N)
    {w : ℝ} (p : OutwardBand N a b) (hp : p.1 ∉ K) (ht : p.2.val < w) :
    outwardPlacement u a b p ∈ selectedWitnessRegion f.boundary a K w := by
  by_cases h : p.2.val ≤ 0
  · apply visibleRegion_subset_selectedWitnessRegion
    rw [mem_visibleRegion, outwardPlacement_height, min_eq_right (by linarith : 0 ≤ -p.2.val)]
  · have hpos : 0 ≤ p.2.val := (lt_of_not_ge h).le
    rw [outwardPlacement, signedChart_of_nonpos u a b _ (by
      change -p.2.val ≤ 0
      linarith)]
    apply (outer_mem_selectedWitnessRegion_iff _ _ _ _ _).mpr
    exact Or.inr ⟨hp, by change -w < -p.2.val; linarith⟩

/-- Completion of a strict branch preserves its moving-component witness
membership at any independently specified upper cutoff. -/
theorem completeStrictSourceBranch_mem_selectedWitnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) {w : ℝ} (hwa : w ≤ a)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hstrip : ∀ z, (branch z).2 ∈ Ioo (-b) w) (K : Set N)
    (z : V) (hK : (branch z).1 ∉ K) {cutoff : ℝ} (ht : (branch z).2 < cutoff) :
    completeStrictSourceBranch u a b hwa branch hstrip z ∈
      selectedWitnessRegion f.boundary a K cutoff :=
  outwardPlacement_mem_selectedWitnessRegion u a b K _ hK ht

end WorkingCollar

namespace ImmersedRegion.LocalBoundaryGraph
open TameGrowth WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Every point of the complete inverse ball branch has the center's
clopen component membership. The estimate concerns the entire ball. -/
theorem inwardBallSection_mem_clopen_iff (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hradius : 0 ≤ radius)
    (hsize : |depth|+2*radius ≤ R/32) {K : Set N} (hK : IsClopen K)
    (z : ball (f.boundaryMap y - depth • normal.map y) radius) :
    (g.inwardBallSection hc hR depth radius z).1 ∈ K ↔ y ∈ K := by
  have hbox := g.inwardBallSection_mem_box hc hR hradius hsize z
  have hgraph := g.boundaryEDist_le_two_mul
    (mem_ball_self (by positivity : 0 < R/8))
    (hbox.1.trans_lt (by linarith : R/32 < R/8))
  rw [g.basepoint] at hgraph
  exact (f.mem_clopen_iff_of_boundaryEDist_lt_top hK
    (hgraph.trans_lt ENNReal.ofReal_lt_top)).symm

/-- The explicit larger round branch, with both full and inner ranges
inside their selected witness regions. -/
theorem exists_large_roundEnclosure_selected_branch [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) {K : Set N} (hK : IsClopen K) (hy : y ∉ K)
    {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    ∃ B : ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+6)*r) → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧
      (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ selectedWitnessRegion f.boundary (8*r) K (6*r) ∧
      (∀ z, z.val ∈ ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+2)*r) →
          B z ∈ selectedWitnessRegion f.boundary (8*r) K (2*r)) ∧
      (closedBall (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+3)*r) ⊆
          ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
            ((causalRoundFactor D H+6)*r)) ∧
      (∀ (b₀ : ℝ) (A : Set (N × ℝ)),
        A ⊆ Set.range (g.inwardBallSection hc hR ((causalRoundFactor D H+1)*r)
          ((causalRoundFactor D H+6)*r)) →
        outwardPlacement u (8*r) b₀ '' (bandProjection (8*r) b₀ ⁻¹' A) ⊆ Set.range B) := by
  let L := causalRoundFactor D H
  let V := ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r) ((L+6)*r)
  let branch : V → N × ℝ := g.inwardBallSection hc hR ((L+1)*r) ((L+6)*r)
  have hL : 0 < L := causalRoundFactor_pos D H
  have hradius : 0 ≤ (L+6)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hbox := causalRound_scale_large_box hr hscale
  have hsize : |(L+1)*r|+2*((L+6)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    change (3*L+13)*r ≤ R/32 at hbox
    nlinarith
  have hstrip (z : V) : (branch z).2 ∈ Ioo (-(R/4)) (6*r) :=
    g.large_roundEnclosure_source_strip hc hR hr hscale z
  have hnot (z : V) : (branch z).1 ∉ K :=
    fun hz => hy ((g.inwardBallSection_mem_clopen_iff hc hR hradius hsize hK z).mp hz)
  have hwa : 6*r ≤ 8*r := by linarith
  let B := completeStrictSourceBranch u (8*r) (R/4) hwa branch hstrip
  refine ⟨B,
    completeStrictSourceBranch_isOpenEmbedding u (8*r) (R/4) (by positivity) (by linarith)
      (by positivity) hwa branch hstrip (g.inwardBallSection_isOpenEmbedding hc hR hradius hsize),
    completeStrictSourceBranch_rightInverse u (8*r) (R/4) (by positivity) (by linarith)
      hwa branch hstrip (g.inwardBallSection_rightInverse hc hR hradius hsize),?_,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact completeStrictSourceBranch_mem_selectedWitnessRegion u (8*r) (R/4)
      hwa branch hstrip K z (hnot z) (hstrip z).2
  · intro z hz
    have hinner := g.roundEnclosure_source_strip hc hR hr hscale ⟨z.val,hz⟩
    exact completeStrictSourceBranch_mem_selectedWitnessRegion u (8*r) (R/4)
      hwa branch hstrip K z (hnot z) hinner.2
  · exact closedBall_subset_ball (by nlinarith)
  · intro b₀ A hA
    exact completeStrictSourceBranch_contains_transfer_any_depth u (8*r) b₀ (R/4)
      hwa branch hstrip hA

end ImmersedRegion.LocalBoundaryGraph

namespace ImmersedRegion
open TameGrowth WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Curvature supplies a complete comparison ball on a moving component.
The entire large branch and its round outer witness lie in the selected
hosts, with the original source containment adapter and unchanged scales. -/
theorem CurvatureBound.exists_causalRound_selected_branch
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R) (y : N)
    {K : Set N} (hK : IsClopen K) (hy : y ∉ K)
    {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    let center := causalRoundCenter (f.boundaryMap y) (normal.map y) D H r
    let S := causalRoundFactor D H*r
    let q := (causalRoundFactor D H+6)*r
    ∃ B : ball center q → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧
      (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ selectedWitnessRegion f.boundary (8*r) K (6*r) ∧
      Set.range B ∩ extendedMap f normal (8*r) ⁻¹' ball center (S+2*r) ⊆
        selectedWitnessRegion f.boundary (8*r) K (2*r) ∧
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
    g.exists_large_roundEnclosure_selected_branch hc u hR hK hy hr hscale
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

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_mem_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_mem_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_mem_clopen_iff,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_large_roundEnclosure_selected_branch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_causalRound_selected_branch] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
