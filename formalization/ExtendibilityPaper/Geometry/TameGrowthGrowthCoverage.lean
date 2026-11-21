import ExtendibilityPaper.Geometry.TameGrowthSourceGate
import ExtendibilityPaper.Geometry.TameGrowthCoordinateFamily
import ExtendibilityPaper.Geometry.TameGrowthNormalizedLayers

/-!
# Every newly grown source point lies in a gate of the active color

A positive height increment forces a positive normalized weight in the
current color. Its exact coordinate-tent support supplies a source graph
disk containing the point. The interval between the old and new heights
lies between that graph's buffered sheets, hence in the graph-band summand
of the corresponding physical gate and its copy on the source collar.
-/

noncomputable section
open Set Finset
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

namespace TameGrowth

variable {I X : Type*} [Fintype I]

/-- A strictly increasing schedule step has an active positive weight of
that color. No assumption of a positive total is needed: zero total cannot
produce a positive normalized layer. -/
theorem exists_positive_weight_of_height_step (q : I → X → ℝ)
    (hq : ∀ i x, 0 ≤ q i x) {n : ℕ} (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (k : ℕ) (x : X)
    (hstep : height n growth micro (normalizedLayerWeight q color) k x <
      height n growth micro (normalizedLayerWeight q color) (k+1) x) :
    ∃ i : I, (color i).val = k ∧ 0 < q i x := by
  have hamp : 0 ≤ growth + 4*n*micro := by positivity
  rw [height_succ] at hstep
  have hlayer : 0 < normalizedLayerWeight q color k x := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos hamp (le_of_not_gt h)
    linarith
  have hex : ∃ i ∈ Finset.univ.filter (fun i => (color i).val = k),
      0 < normalizedWeight q i x := by
    by_contra! h
    have hsum := Finset.sum_nonpos h
    change normalizedLayerWeight q color k x ≤ 0 at hsum
    linarith
  obtain ⟨i,hi,hpos⟩ := hex
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  have hne : q i x ≠ 0 := by
    intro hz
    simp only [normalizedWeight, hz, zero_div] at hpos
    exact lt_irrefl _ hpos
  exact lt_of_le_of_ne (hq i x) hne.symm

end TameGrowth

namespace ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The graph-band summand belongs to the copied source gate support,
without any additional metric margins or height hypotheses. -/
theorem LocalBoundaryGraph.sourcePlacement_mem_sourceGraphGate_of_mem_band
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (s : ℝ)
    (lower upper : normalHyperplane (normal.map y) → ℝ) (micro : ℝ)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : z ∈ graphBand (Metric.closedBall (f.projectedBoundary normal y y) s) lower upper) :
    g.sourcePlacement z ∈ (g.sourceGraphGate hc hR s lower upper micro).support := by
  exact ⟨z,Or.inl (Or.inl ⟨z,hz,rfl⟩),rfl⟩

/-- Every point added by a normalized coordinate-tent stage belongs to one
of the actual source gates assigned to the current color. -/
theorem source_growth_new_points_covered
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (_hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) {p : N × ℝ}
    (hp : p ∈
      subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) (k+1)) \
      subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k)) :
    ∃ i : I, (color i).val = k ∧
      p ∈ ((g i).sourceGraphGate hc hR s
        (lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k ∘ (g i).map)
        (upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k ∘ (g i).map)
        micro).support := by
  let q := coordinateTentFamily center g s
  have hupper : p.2 ≤ height n growth micro (normalizedLayerWeight q color) (k+1) p.1 := hp.1
  have hlower : height n growth micro (normalizedLayerWeight q color) k p.1 < p.2 :=
    lt_of_not_ge hp.2
  obtain ⟨i,hi,hqi⟩ := exists_positive_weight_of_height_step q
    (coordinateFamily_nonneg center g hsR) color hgrowth hmicro k p.1 (hlower.trans_le hupper)
  have hmem : p.1 ∈ (g i).map '' Metric.ball (f.projectedBoundary normal (center i) (center i)) s :=
    ((g i).coordinateTent_pos_iff hsR p.1).mp hqi
  obtain ⟨v,hv,hvp⟩ := hmem
  refine ⟨i,hi,?_⟩
  have hband : (v,p.2) ∈ graphBand
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) s)
      (lowerSurface n growth micro (normalizedLayerWeight q color) k ∘ (g i).map)
      (upperSurface n growth micro (normalizedLayerWeight q color) k ∘ (g i).map) := by
    refine ⟨Metric.ball_subset_closedBall hv,?_,?_⟩
    · change height n growth micro (normalizedLayerWeight q color) k ((g i).map v) - 2*micro < p.2
      rw [hvp]
      linarith
    · change p.2 ≤ height n growth micro (normalizedLayerWeight q color) (k+1) ((g i).map v) + 2*micro
      rw [hvp]
      linarith
  have h := (g i).sourcePlacement_mem_sourceGraphGate_of_mem_band hc hR s _ _ micro hband
  have heq : (g i).sourcePlacement (v,p.2) = p := Prod.ext hvp rfl
  rwa [heq] at h

/-- Set-theoretic coverage of the newly added subgraph by the union of all
gate supports in the active color. -/
theorem source_growth_difference_subset_supports
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) (k+1)) \
      subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k) ⊆
    ⋃ i : I, ⋃ (_ : (color i).val = k),
      ((g i).sourceGraphGate hc hR s
        (lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k ∘ (g i).map)
        (upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k ∘ (g i).map)
        micro).support := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := source_growth_new_points_covered center g hc hR hs hsR color hgrowth hmicro k hp
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hp⟩⟩

/-- The coverage theorem in the form used for a fixed family of gates,
where each gate carries its own color's sheet formula. -/
theorem source_growth_difference_subset_ownColor_supports
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : Fin n) :
    subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) (k.val+1)) \
      subgraph (height n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color) k.val) ⊆
    {p | ∃ i : I, color i = k ∧ p ∈
      ((g i).sourceGraphGate hc hR s
        (lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color)
          (color i).val ∘ (g i).map)
        (upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center g s) color)
          (color i).val ∘ (g i).map) micro).support} := by
  intro p hp
  obtain ⟨i,hi,hmem⟩ := source_growth_new_points_covered center g hc hR hs hsR color
    hgrowth hmicro k.val hp
  refine ⟨i,Fin.ext hi,?_⟩
  simpa only [hi] using hmem

end ImmersedRegion
end ExtendibilityPaper.Geometry
