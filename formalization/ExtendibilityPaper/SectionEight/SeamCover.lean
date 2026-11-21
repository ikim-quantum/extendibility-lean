import ExtendibilityPaper.Quantum.BoundaryGluing

/-!
# Reference patches at a gluing seam

In the proof of `thm:boundary_gluing`, the overlap of the two witness
regions has width twice the reference radius.  Its signed collar coordinate
separates the two exclusive pieces.  The estimate below is made on each
lifted ball individually, so sheets of an immersion need not be separated
in the Euclidean image.
-/

namespace ExtendibilityPaper.ImmersedConstraints

variable {E P : Type*} [MetricSpace E] [ProperSpace E] [TopologicalSpace P]
  [CompactSpace P] {H : AmbientSpinSystem E} (s : Source H P)
  {U : Set E} {r R : ℝ} {M N : Set P}

/-- A ball crossing both exclusive pieces would have signed-height
oscillation at least `2*r`, impossible on an open ball of radius `r`. -/
theorem admittedBallsInOnePart_of_seamHeight
    (height : P → ℝ)
    (hleft : ∀ x ∈ M \ N, height x ≤ -r)
    (hright : ∀ x ∈ N \ M, r ≤ height x)
    (hmetric : ∀ (q : ReferenceQuery s U (M ∪ N) R r), ∀ x ∈ q.branch.patch,
      ∀ y ∈ q.branch.patch, height y - height x ≤ dist (s.map x) (s.map y)) :
    AdmittedBallsInOnePart s U R r M N := by
  classical
  intro q
  by_cases hM : q.branch.patch ⊆ M
  · exact Or.inl hM
  right
  by_contra hN
  obtain ⟨y, hy, hyM⟩ := Set.not_subset.mp hM
  obtain ⟨x, hx, hxN⟩ := Set.not_subset.mp hN
  have hxM := (q.patch_subset hx).resolve_right hxN
  have hyN := (q.patch_subset hy).resolve_left hyM
  have hxy := hmetric q x hx y hy
  have hxball := Metric.mem_ball.mp (q.branch.map_mem_ball hx)
  have hyball := Metric.mem_ball.mp (q.branch.map_mem_ball hy)
  have hdist := dist_triangle_right (s.map x) (s.map y) q.center
  linarith [hleft x ⟨hxM, hxN⟩, hright y ⟨hyN, hyM⟩]

/-- Cutting a signed collar at zero with half-open intervals splits
the seam tensor factors, including at the two endpoints. -/
theorem seamSplit_of_height (height : P → ℝ)
    (hseam : M ∩ N = {x | -r ≤ height x ∧ height x < r}) :
    s.SeamSplit M N
      {x | -r ≤ height x ∧ height x < 0}
      {x | 0 ≤ height x ∧ height x < r} := by
  constructor
  · ext p
    simp only [hseam, Finset.mem_union, s.mem_regionSites, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases lt_or_ge (height _) 0 with h | h
      · exact Or.inl ⟨hlo, h⟩
      · exact Or.inr ⟨h, hhi⟩
    · rintro (⟨hlo, hneg⟩ | ⟨hpos, hhi⟩)
      · exact ⟨hlo, by linarith⟩
      · exact ⟨by linarith, hhi⟩
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [s.mem_regionSites, Set.mem_ofPred_eq] at hp hq
    exact (not_lt_of_ge hq.1) hp.2

end ExtendibilityPaper.ImmersedConstraints
