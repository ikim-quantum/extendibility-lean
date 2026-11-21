import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds
import ExtendibilityPaper.Quantum.TameSelectedTransportReadoutPath

/-! Uniform joint embeddings for moving annular witnesses. The physical
separation is tested only on the original sources. The proof derives the
embedding of the disjoint union of their two completed sources. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

theorem completion_dist_original (p : Point b R) {w : ℝ} (hw : 0 ≤ w) (z : Completion b w) :
    dist (p.completedMap w z) (p.f.map z.val.1) ≤ w := by
  obtain ⟨s,rfl⟩ := cover_surjective b w z
  cases s with
  | inl x =>
    change dist (p.completedMap w (original b w x)) (p.f.map x) ≤ w
    simpa only [p.completedMap_original,dist_self] using hw
  | inr x =>
    change dist (p.completedMap w (outer b w x)) (p.f.map (b.inclusion x.1)) ≤ w
    rw [p.completedMap_outer_dist]
    linarith [x.2.property.1]

/-- A positive gap gives a quantitative lower bound on the completed
images even when the ambient bridge self-intersects elsewhere. -/
theorem completion_clearance (p q : Point b R) {gap w : ℝ} (hw : 0 ≤ w)
    (hgap : ∀ x y, gap ≤ dist (p.f.map x) (q.f.map y)) (x y : Completion b w) :
    gap-2*w ≤ dist (p.completedMap w x) (q.completedMap w y) := by
  have h := dist_triangle (p.f.map x.val.1) (p.completedMap w x) (q.f.map y.val.1)
  have k := dist_triangle (p.completedMap w x) (q.completedMap w y) (q.f.map y.val.1)
  rw [dist_comm (p.f.map x.val.1) (p.completedMap w x)] at h
  linarith [hgap x.val.1 y.val.1,completion_dist_original p hw x,completion_dist_original q hw y]

/-- One strictly positive working width works throughout a compact
deformation and for every narrower closed collar. -/
theorem uniform_separated_completions (p q : P → Point b R) (hp : Continuous p) (hq : Continuous q)
    (hR : 0<R) {gap : ℝ} (hg : 0<gap) (hi : ∀ t, Function.Injective (p t).f.map)
    (hj : ∀ t, Function.Injective (q t).f.map)
    (hgap : ∀ t x y, gap ≤ dist ((p t).f.map x) ((q t).f.map y)) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ t w, 0≤w → w≤ε →
      IsClosedEmbedding (Sum.elim ((p t).completedMap w) ((q t).completedMap w)) ∧
      ∀ x y, gap/2 ≤ dist ((p t).completedMap w x) ((q t).completedMap w y) := by
  obtain ⟨a,ha,haR,hpa⟩ := Point.exists_uniform_small_embedded_completion p hp hR hi
  obtain ⟨c,hc,_,hqc⟩ := Point.exists_uniform_small_embedded_completion q hq hR hj
  let ε := min a (min c (gap/4))
  refine ⟨ε,lt_min ha (lt_min hc (by positivity)),(min_le_left _ _).trans_lt haR,?_⟩
  intro t w hw hε
  have hwg : w≤gap/4 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdist (x y : Completion b w) : gap/2 ≤ dist ((p t).completedMap w x) ((q t).completedMap w y) := by
    linarith [completion_clearance (p t) (q t) hw (hgap t) x y]
  refine ⟨(((p t).continuous_completedMap w).sumElim ((q t).continuous_completedMap w)).isClosedEmbedding ?_, hdist⟩
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl ((hpa t w hw (hε.trans (min_le_left _ _))).injective he)
  · change (p t).completedMap w x = (q t).completedMap w y at he
    have := hdist x y
    rw [he,dist_self] at this
    linarith
  · change (q t).completedMap w x = (p t).completedMap w y at he
    have := hdist y x
    rw [he,dist_self] at this
    linarith
  · exact congrArg Sum.inr ((hqc t w hw (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))).injective he)

end ExtendibilityPaper.SectionNine.MovingAnnuli
