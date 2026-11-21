import ExtendibilityPaper.Geometry.TameGrowthPacking
import ExtendibilityPaper.Geometry.TameGrowthColoring

/-!
# Packing in local source coordinates

Only the source metric ball under consideration is embedded isometrically in
Euclidean space. There is no global embedding assumption: different source
occurrences may have the same image under an immersion. The local isometries
are explicit hypotheses; their construction from geometric admissibility is
a separate obligation.
-/

noncomputable section

open Metric Set

namespace ExtendibilityPaper.Geometry

variable {X V : Type*} [MetricSpace X]

/-- Packing for finite indexed centers contained in one source ball with
isometric Euclidean coordinates. Distinct indices stay distinct because
positive separation and the local isometry preserve their distances. -/
theorem local_isometry_index_card_le_packingBound (d : ℕ)
    (s : Finset V) (p : V → X) (x : X) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hratio : b ≤ K * a)
    (e : Metric.ball x b → EuclideanSpace ℝ (Fin d)) (he : Isometry e)
    (hmem : ∀ i ∈ s, dist (p i) x < b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a ≤ dist (p i) (p j)) :
    s.card ≤ packingBound d K := by
  classical
  let q : s → EuclideanSpace ℝ (Fin d) := fun i => e ⟨p i, hmem i i.property⟩
  let origin : Metric.ball x b := ⟨x, by simpa using hb⟩
  have hq : ∀ i j : s, dist (q i) (q j) = dist (p i) (p j) := by
    intro i j
    exact he.dist_eq _ _
  have hqx : ∀ i : s, dist (q i) (e origin) = dist (p i) x := by
    intro i
    exact he.dist_eq _ _
  have hbound : ∀ i ∈ (Finset.univ : Finset s), dist (q i) (e origin) ≤ b := by
    intro i hi
    rw [hqx]
    exact (hmem i i.property).le
  have hsep' : ∀ i ∈ (Finset.univ : Finset s), ∀ j ∈ Finset.univ,
      i ≠ j → a ≤ dist (q i) (q j) := by
    intro i hi j hj hij
    rw [hq]
    exact hsep i i.property j j.property (fun h => hij (Subtype.ext h))
  have h := euclidean_index_card_le_packingBound d Finset.univ q (e origin)
    ha hK hratio hbound hsep'
  simpa using h

/-- The number of active centers in an arbitrary source ball is bounded using
coordinates on that ball alone. The local count includes multiplicity of the
indices, and positive separation rules out duplicate source centers. -/
theorem local_isometry_close_filter_card_le_packingBound [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) (x : X) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hratio : b ≤ K * a)
    (e : Metric.ball x b → EuclideanSpace ℝ (Fin d)) (he : Isometry e)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    (Finset.univ.filter (fun i => dist x (p i) < b)).card ≤ packingBound d K := by
  apply local_isometry_index_card_le_packingBound d _ p x ha hb hK hratio e he
  · intro i hi
    simpa only [dist_comm] using (Finset.mem_filter.mp hi).2
  · intro i hi j hj hij
    exact hsep i j hij

/-- Source balls with local isometries have a uniform dimension-only active
count. No common coordinate chart is required for different source balls. -/
theorem close_filter_card_le_of_local_isometries [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hratio : b ≤ K * a)
    (hcharts : ∀ x : X, ∃ e : Metric.ball x b → EuclideanSpace ℝ (Fin d), Isometry e)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∀ x : X, (Finset.univ.filter (fun i => dist x (p i) < b)).card ≤ packingBound d K := by
  intro x
  obtain ⟨e, he⟩ := hcharts x
  exact local_isometry_close_filter_card_le_packingBound d p x ha hb hK hratio e he hsep

/-- The local packing bound yields a dimension-only separated coloring of the
source centers, even when no global isometric embedding exists. -/
theorem exists_separated_coloring_of_local_isometries [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hratio : b ≤ K * a)
    (hcharts : ∀ x : X, ∃ e : Metric.ball x b → EuclideanSpace ℝ (Fin d), Isometry e)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∃ color : V → Fin (packingBound d K),
      ∀ i j, i ≠ j → color i = color j → b ≤ dist (p i) (p j) := by
  apply exists_separated_coloring p hb
  intro i
  exact close_filter_card_le_of_local_isometries d p ha hb hK hratio hcharts hsep (p i)

/-- Local charts also yield an actual partition into layers of pairwise
disjoint radius-`b/2` source balls. -/
theorem exists_disjoint_ball_layers_of_local_isometries [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hratio : b ≤ K * a)
    (hcharts : ∀ x : X, ∃ e : Metric.ball x b → EuclideanSpace ℝ (Fin d), Isometry e)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∃ layers : Fin (packingBound d K) → Finset V,
      (∀ i, ∃! k, i ∈ layers k) ∧
      ∀ k, ∀ i ∈ layers k, ∀ j ∈ layers k, i ≠ j →
        Disjoint (Metric.ball (p i) (b / 2)) (Metric.ball (p j) (b / 2)) := by
  apply exists_disjoint_ball_layers p hb
  intro i
  exact close_filter_card_le_of_local_isometries d p ha hb hK hratio hcharts hsep (p i)

end ExtendibilityPaper.Geometry
