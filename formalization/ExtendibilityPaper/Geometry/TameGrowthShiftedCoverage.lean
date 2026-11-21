import ExtendibilityPaper.Geometry.TameGrowthGrowthCoverage

/-!
# Gate coverage for growth from an arbitrary signed collar height

Adding a constant starting height does not change which coordinate tents
are active in a growth stage. The gates here are constructed from the
shifted sheets themselves in the original physical collar chart.
-/

noncomputable section
open Set Finset
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Newly grown points at a signed starting height belong to a gate
constructed from the shifted sheets of the active color. -/
theorem shifted_source_growth_new_points_covered
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (_hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) (start : ℝ) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) {p : N × ℝ}
    (hp : p ∈
      subgraph (fun x => start + height n growth micro
        (normalizedLayerWeight (coordinateTentFamily center g s) color) (k+1) x) \
      subgraph (fun x => start + height n growth micro
        (normalizedLayerWeight (coordinateTentFamily center g s) color) k x)) :
    ∃ i : I, (color i).val = k ∧
      p ∈ ((g i).sourceGraphGate hc hR s
        ((fun x => start + lowerSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) k x) ∘ (g i).map)
        ((fun x => start + upperSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) k x) ∘ (g i).map)
        micro).support := by
  let q := coordinateTentFamily center g s
  have hupper : p.2 ≤ start + height n growth micro
      (normalizedLayerWeight q color) (k+1) p.1 := hp.1
  have hlower : start + height n growth micro
      (normalizedLayerWeight q color) k p.1 < p.2 := lt_of_not_ge hp.2
  have hstep : height n growth micro (normalizedLayerWeight q color) k p.1 <
      height n growth micro (normalizedLayerWeight q color) (k+1) p.1 := by linarith
  obtain ⟨i,hi,hqi⟩ := exists_positive_weight_of_height_step q
    (coordinateFamily_nonneg center g hsR) color hgrowth hmicro k p.1 hstep
  have hmem : p.1 ∈ (g i).map '' Metric.ball
      (f.projectedBoundary normal (center i) (center i)) s :=
    ((g i).coordinateTent_pos_iff hsR p.1).mp hqi
  obtain ⟨v,hv,hvp⟩ := hmem
  refine ⟨i,hi,?_⟩
  have hband : (v,p.2) ∈ graphBand
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) s)
      ((fun x => start + lowerSurface n growth micro
        (normalizedLayerWeight q color) k x) ∘ (g i).map)
      ((fun x => start + upperSurface n growth micro
        (normalizedLayerWeight q color) k x) ∘ (g i).map) := by
    refine ⟨Metric.ball_subset_closedBall hv,?_,?_⟩
    · change start + (height n growth micro (normalizedLayerWeight q color) k
        ((g i).map v) - 2*micro) < p.2
      rw [hvp]
      linarith
    · change p.2 ≤ start + (height n growth micro (normalizedLayerWeight q color) (k+1)
        ((g i).map v) + 2*micro)
      rw [hvp]
      linarith
  have h := (g i).sourcePlacement_mem_sourceGraphGate_of_mem_band hc hR s _ _ micro hband
  have heq : (g i).sourcePlacement (v,p.2) = p := Prod.ext hvp rfl
  rwa [heq] at h

/-- Union form of shifted gate coverage. -/
theorem shifted_source_growth_difference_subset_supports
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) (start : ℝ) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    subgraph (fun x => start + height n growth micro
      (normalizedLayerWeight (coordinateTentFamily center g s) color) (k+1) x) \
      subgraph (fun x => start + height n growth micro
        (normalizedLayerWeight (coordinateTentFamily center g s) color) k x) ⊆
    ⋃ i : I, ⋃ (_ : (color i).val = k),
      ((g i).sourceGraphGate hc hR s
        ((fun x => start + lowerSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) k x) ∘ (g i).map)
        ((fun x => start + upperSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) k x) ∘ (g i).map)
        micro).support := by
  intro p hp
  obtain ⟨i,hi,hmem⟩ := shifted_source_growth_new_points_covered center g hc hR hs hsR
    color start hgrowth hmicro k hp
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hmem⟩⟩

/-- Circuit-ready coverage: every gate uses its own color's shifted
sheet formula, and the newly grown set is covered by the active color. -/
theorem shifted_source_growth_difference_subset_ownColor_supports
    {I : Type*} [Fintype I] (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s < R/8)
    {n : ℕ} (color : I → Fin n) (start : ℝ) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : Fin n) :
    subgraph (fun x => start + height n growth micro
      (normalizedLayerWeight (coordinateTentFamily center g s) color) (k.val+1) x) \
      subgraph (fun x => start + height n growth micro
        (normalizedLayerWeight (coordinateTentFamily center g s) color) k.val x) ⊆
    {p | ∃ i : I, color i = k ∧ p ∈
      ((g i).sourceGraphGate hc hR s
        ((fun x => start + lowerSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) (color i).val x) ∘ (g i).map)
        ((fun x => start + upperSurface n growth micro
          (normalizedLayerWeight (coordinateTentFamily center g s) color) (color i).val x) ∘ (g i).map)
        micro).support} := by
  intro p hp
  obtain ⟨i,hi,hmem⟩ := shifted_source_growth_new_points_covered center g hc hR hs hsR
    color start hgrowth hmicro k.val hp
  refine ⟨i,Fin.ext hi,?_⟩
  simpa only [hi] using hmem

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shifted_source_growth_new_points_covered,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shifted_source_growth_difference_subset_supports,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shifted_source_growth_difference_subset_ownColor_supports] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
