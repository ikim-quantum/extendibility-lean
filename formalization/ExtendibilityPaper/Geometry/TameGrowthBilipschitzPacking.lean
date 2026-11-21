import ExtendibilityPaper.Geometry.TameGrowthNet

/-!
# Packing in charts with controlled inverse distortion

An `a`-separated family in a source ball becomes `a/L`-separated in Euclidean
coordinates if source distances are at most `L` times coordinate distances.
A radius bound on the coordinate image then gives a genuine volume packing
bound. Compactness constructs the finite net, and that bound constructs the
separated colors and disjoint support layers. No local count is assumed.
-/

noncomputable section

open Metric Set

namespace ExtendibilityPaper.Geometry

variable {X V : Type*} [MetricSpace X]

/-- Local packing needs only an inverse distance bound and a bounded coordinate
image; the coordinate map need not preserve source distances. -/
theorem local_bilipschitz_index_card_le_packingBound (d : ℕ)
    (s : Finset V) (p : V → X) (x : X) {a b K L : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hK : 0 ≤ K) (hratio : b ≤ K * (a / L))
    (e : Metric.ball x b → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d))
    (hinverse : ∀ u v, dist u v ≤ L * dist (e u) (e v))
    (hradius : ∀ u, dist (e u) center ≤ b)
    (hmem : ∀ i ∈ s, dist (p i) x < b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a ≤ dist (p i) (p j)) :
    s.card ≤ packingBound d K := by
  classical
  let q : s → EuclideanSpace ℝ (Fin d) := fun i => e ⟨p i, hmem i i.property⟩
  have hbound : ∀ i ∈ (Finset.univ : Finset s), dist (q i) center ≤ b := by
    intro i _
    exact hradius ⟨p i, hmem i i.property⟩
  have hsep' : ∀ i ∈ (Finset.univ : Finset s), ∀ j ∈ Finset.univ,
      i ≠ j → a / L ≤ dist (q i) (q j) := by
    intro i _ j _ hij
    apply (div_le_iff₀ hL).mpr
    rw [mul_comm]
    exact (hsep i i.property j j.property (fun h => hij (Subtype.ext h))).trans
      (hinverse ⟨p i, hmem i i.property⟩ ⟨p j, hmem j j.property⟩)
  have h := euclidean_index_card_le_packingBound d Finset.univ q center
    (div_pos ha hL) hK hratio hbound hsep'
  simpa using h

/-- The nearby source-center count follows from a concrete distorted chart. -/
theorem local_bilipschitz_close_filter_card_le_packingBound [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) (x : X) {a b K L : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hK : 0 ≤ K) (hratio : b ≤ K * (a / L))
    (e : Metric.ball x b → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d))
    (hinverse : ∀ u v, dist u v ≤ L * dist (e u) (e v))
    (hradius : ∀ u, dist (e u) center ≤ b)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    (Finset.univ.filter (fun i => dist x (p i) < b)).card ≤ packingBound d K := by
  apply local_bilipschitz_index_card_le_packingBound d _ p x ha hL hK hratio
    e center hinverse hradius
  · intro i hi
    simpa only [dist_comm] using (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    exact hsep i j hij

/-- A nonexpanding coordinate map sends the source ball into the corresponding
coordinate ball. Together with inverse distortion this supplies both packing
hypotheses directly, as for a graph projection. -/
theorem local_bilipschitz_close_filter_card_le_of_lipschitz [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) (x : X) {a b K L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hK : 0 ≤ K)
    (hratio : b ≤ K * (a / L))
    (e : Metric.ball x b → EuclideanSpace ℝ (Fin d))
    (hinverse : ∀ u v, dist u v ≤ L * dist (e u) (e v))
    (he : LipschitzWith 1 e)
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    (Finset.univ.filter (fun i => dist x (p i) < b)).card ≤ packingBound d K := by
  let origin : Metric.ball x b := ⟨x, Metric.mem_ball_self hb⟩
  apply local_bilipschitz_close_filter_card_le_packingBound d p x ha hL hK hratio
    e (e origin) hinverse _ hsep
  intro u
  have h : dist (e u) (e origin) ≤ dist (u : X) x := by
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, origin] using he.dist_le_mul u origin
  have hu : dist (u : X) x < b := u.property
  exact h.trans hu.le

/-- Charts may vary with the source ball; no global embedding is needed. -/
theorem close_filter_card_le_of_local_bilipschitz_charts [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K L : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hK : 0 ≤ K) (hratio : b ≤ K * (a / L))
    (hcharts : ∀ x : X, ∃ e : Metric.ball x b → EuclideanSpace ℝ (Fin d),
      ∃ center, (∀ u v, dist u v ≤ L * dist (e u) (e v)) ∧
        (∀ u, dist (e u) center ≤ b))
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∀ x : X, (Finset.univ.filter (fun i => dist x (p i) < b)).card ≤ packingBound d K := by
  intro x
  obtain ⟨e, center, hinverse, hradius⟩ := hcharts x
  exact local_bilipschitz_close_filter_card_le_packingBound d p x ha hL hK hratio
    e center hinverse hradius hsep

/-- The local chart estimates give an actual separated coloring. -/
theorem exists_separated_coloring_of_local_bilipschitz_charts [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hK : 0 ≤ K)
    (hratio : b ≤ K * (a / L))
    (hcharts : ∀ i : V, ∃ e : Metric.ball (p i) b → EuclideanSpace ℝ (Fin d),
      ∃ center, (∀ u v, dist u v ≤ L * dist (e u) (e v)) ∧
        (∀ u, dist (e u) center ≤ b))
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∃ color : V → Fin (packingBound d K),
      ∀ i j, i ≠ j → color i = color j → b ≤ dist (p i) (p j) := by
  apply exists_separated_coloring p hb
  intro i
  obtain ⟨e, center, hinverse, hradius⟩ := hcharts i
  exact local_bilipschitz_close_filter_card_le_packingBound d p (p i)
    ha hL hK hratio e center hinverse hradius hsep

/-- The same chart estimates partition the centers into disjoint support-ball
layers of radius `b/2`. -/
theorem exists_disjoint_ball_layers_of_local_bilipschitz_charts [Fintype V] [DecidableEq V]
    (d : ℕ) (p : V → X) {a b K L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hK : 0 ≤ K)
    (hratio : b ≤ K * (a / L))
    (hcharts : ∀ i : V, ∃ e : Metric.ball (p i) b → EuclideanSpace ℝ (Fin d),
      ∃ center, (∀ u v, dist u v ≤ L * dist (e u) (e v)) ∧
        (∀ u, dist (e u) center ≤ b))
    (hsep : ∀ i j, i ≠ j → a ≤ dist (p i) (p j)) :
    ∃ layers : Fin (packingBound d K) → Finset V,
      (∀ i, ∃! k, i ∈ layers k) ∧
      ∀ k, ∀ i ∈ layers k, ∀ j ∈ layers k, i ≠ j →
        Disjoint (Metric.ball (p i) (b / 2)) (Metric.ball (p j) (b / 2)) := by
  apply exists_disjoint_ball_layers p hb
  intro i
  obtain ⟨e, center, hinverse, hradius⟩ := hcharts i
  exact local_bilipschitz_close_filter_card_le_packingBound d p (p i)
    ha hL hK hratio e center hinverse hradius hsep

/-- Compactness constructs a finite separated net. Local charts then prove its
nearby-center count and split the net into separated colors and disjoint
radius-`b/2` support layers. Charts are needed only at points of the compact set. -/
theorem exists_net_and_layers_of_local_bilipschitz_charts (d : ℕ)
    {S : Set X} (hS : IsCompact S) {a b K L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hK : 0 ≤ K)
    (hratio : b ≤ K * (a / L))
    (hcharts : ∀ x ∈ S, ∃ e : Metric.ball x b → EuclideanSpace ℝ (Fin d),
      ∃ center, (∀ u v, dist u v ≤ L * dist (e u) (e v)) ∧
        (∀ u, dist (e u) center ≤ b)) :
    ∃ s : Finset X, (↑s : Set X) ⊆ S ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧
      (∀ x ∈ S, ∃ y ∈ s, dist x y < a) ∧
      (∀ x ∈ S, (s.filter (fun y => dist x y < b)).card ≤ packingBound d K) ∧
      (∃ color : s → Fin (packingBound d K),
        ∀ i j, i ≠ j → color i = color j → b ≤ dist (i : X) (j : X)) ∧
      ∃ layers : Fin (packingBound d K) → Finset s,
        (∀ i : s, ∃! k, i ∈ layers k) ∧
        (∀ k, ∀ i ∈ layers k, ∀ j ∈ layers k, i ≠ j → b ≤ dist (i : X) (j : X)) ∧
        ∀ k, ∀ i ∈ layers k, ∀ j ∈ layers k, i ≠ j →
          Disjoint (Metric.ball (i : X) (b / 2)) (Metric.ball (j : X) (b / 2)) := by
  classical
  obtain ⟨s, hs, hsep, hcover⟩ := exists_finite_separated_net hS ha
  let p : s → X := Subtype.val
  have hsep' : ∀ i j : s, i ≠ j → a ≤ dist (p i) (p j) := by
    intro i j hij
    exact hsep i i.property j j.property (fun h => hij (Subtype.ext h))
  have hcount : ∀ x ∈ S,
      (Finset.univ.filter (fun i : s => dist x (p i) < b)).card ≤ packingBound d K := by
    intro x hx
    obtain ⟨e, center, hinverse, hradius⟩ := hcharts x hx
    exact local_bilipschitz_close_filter_card_le_packingBound d p x ha hL hK hratio
      e center hinverse hradius hsep'
  have hnear := fun i : s => hcount (p i) (hs i.property)
  obtain ⟨color, hc⟩ := exists_separated_coloring p hb hnear
  obtain ⟨layers, hpartition, hlayers⟩ := exists_separated_layers p hb hnear
  refine ⟨s, hs, hsep, hcover, ?_, ⟨color,hc⟩, layers,hpartition,hlayers,?_⟩
  · intro x hx
    obtain ⟨e, center, hinverse, hradius⟩ := hcharts x hx
    apply local_bilipschitz_index_card_le_packingBound d _ id x ha hL hK hratio
      e center hinverse hradius
    · intro i hi
      simpa only [id_eq, dist_comm] using (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  · intro k i hi j hj hij
    apply Metric.ball_disjoint_ball
    have := hlayers k i hi j hj hij
    linarith

end ExtendibilityPaper.Geometry
