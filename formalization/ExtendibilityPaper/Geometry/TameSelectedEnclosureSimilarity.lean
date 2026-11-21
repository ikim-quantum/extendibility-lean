import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds
import ExtendibilityPaper.Geometry.TamePointSimilarityWitness

/-! Selected witness enclosures for actual centered positive dilations.
The boundary labels, including distinct immersed sheets, are unchanged. -/
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

omit [NeZero d] in
theorem centeredSimilarity_dist (c : Ambient d) (s : ℝ) (hs : 0<s) (x : Ambient d) :
    dist (c-s•c+s•x) c=s*dist x c := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : c-s•c+s•x-c=s•(x-c) := by rw [smul_sub]; abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

/-- A moving-boundary clearance scales before the witness width is selected.
No exterior witness is requested over the fixed labels K. -/
theorem centeredSimilarity_selectedWitness_subset_closedBall
    (p : Point b R) (K : Set N) (c : Ambient d) (L δ s : ℝ) (hs : 0<s)
    (horiginal : range p.f.map⊆closedBall c L)
    (hmoving : ∀n,n∉K→p.f.map (b.inclusion n)∈closedBall c (L-δ))
    (a w : ℝ) (hw : w≤s*δ) :
    (similarity (c-s•c) s hs (LinearIsometryEquiv.refl ℝ (Ambient d)) p).completedMap a ''
      selectedWitnessRegion b a K w ⊆ closedBall c (s*L) := by
  apply completedMap_selectedWitness_subset_closedBall
  · rintro _ ⟨x,rfl⟩
    change dist (c-s•c+s•p.f.map x) c≤s*L
    rw [centeredSimilarity_dist c s hs]
    exact mul_le_mul_of_nonneg_left (horiginal ⟨x,rfl⟩) hs.le
  · intro n hn
    change dist (c-s•c+s•p.f.map (b.inclusion n)) c≤s*L-w
    rw [centeredSimilarity_dist c s hs]
    have h := mul_le_mul_of_nonneg_left (hmoving n hn) hs.le
    nlinarith
end ExtendibilityPaper.Geometry.TameParameterSpace.Point
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredSimilarity_dist,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredSimilarity_selectedWitness_subset_closedBall] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
