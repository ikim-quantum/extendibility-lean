import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Nat.Find
import ExtendibilityPaper.Geometry.TameGrowthPacking
import ExtendibilityPaper.Geometry.TameGrowthColoring

/-!
# Finite separated nets in compact metric sets

Compactness gives a finite cover by balls of radius `a/2`. Every `a`-separated
family injects into this cover, so its cardinality is bounded. A family of
maximal cardinality is then an open `a`-net, with all centers in the original
set. The argument proves existence rather than assuming a chosen net.
-/

noncomputable section

open Metric Set

namespace ExtendibilityPaper.Geometry

variable {X : Type*} [MetricSpace X]

/-- Positive separation bounds the cardinalities of all finite subsets of a
compact metric set, uniformly in the subset. -/
theorem exists_separated_card_bound {S : Set X} (hS : IsCompact S)
    {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ s : Finset X, (↑s : Set X) ⊆ S →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) → s.card ≤ N := by
  classical
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded
    (a / 2) (half_pos ha)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro s hs hsep
  have hchoice : ∀ x : s, ∃ y : t, dist (x : X) (y : X) < a / 2 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (hs x.property))
    exact ⟨⟨y, hy⟩, hxy⟩
  choose f hf using hchoice
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hdist : dist (x : X) (y : X) < a := by
      calc
        dist (x : X) (y : X) ≤ dist (x : X) (f x : X) + dist (f x : X) (y : X) :=
          dist_triangle _ _ _
        _ = dist (x : X) (f x : X) + dist (y : X) (f y : X) := by rw [hxy, dist_comm (f y : X)]
        _ < a := by linarith [hf x, hf y]
    exact (not_lt_of_ge (hsep x x.property y y.property hne)) hdist
  simpa using Fintype.card_le_of_injective f hinj

/-- Every compact metric set has a finite `a`-separated open `a`-net with centers
inside the set. The empty compact set is allowed. -/
theorem exists_finite_separated_net {S : Set X} (hS : IsCompact S)
    {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset X, (↑s : Set X) ⊆ S ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ s, dist x y < a := by
  classical
  obtain ⟨N, hN⟩ := exists_separated_card_bound hS ha
  let P : ℕ → Prop := fun n => ∃ s : Finset X, (↑s : Set X) ⊆ S ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧ s.card = n
  have hzero : P 0 := ⟨∅, by simp⟩
  obtain ⟨s, hs, hsep, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hzero
  refine ⟨s, hs, hsep, ?_⟩
  intro x hx
  by_contra! hbad
  have hxnot : x ∉ s := by
    intro hxs
    have h := hbad x hxs
    rw [dist_self] at h
    exact (not_le_of_gt ha) h
  have hsub : (↑(insert x s) : Set X) ⊆ S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hs hy
  have hsep' : ∀ y ∈ insert x s, ∀ z ∈ insert x s, y ≠ z → a ≤ dist y z := by
    intro y hy z hz hne
    by_cases hyx : y = x
    · subst y
      have hz' : z ∈ s := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hne)
      exact hbad z hz'
    · have hy' : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hyx
      by_cases hzx : z = x
      · subst z
        simpa only [dist_comm] using hbad y hy'
      · have hz' : z ∈ s := (Finset.mem_insert.mp hz).resolve_left hzx
        exact hsep y hy' z hz' hne
  have hlarge : P (insert x s).card := ⟨insert x s, hsub, hsep', rfl⟩
  have hmax := Nat.le_findGreatest (hN (insert x s) hsub hsep') hlarge
  rw [Finset.card_insert_of_notMem hxnot, ← hcard] at hmax
  omega

/-- For a nonempty compact set the constructed net has at least one center. -/
theorem exists_nonempty_finite_separated_net {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset X, s.Nonempty ∧ (↑s : Set X) ⊆ S ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ s, dist x y < a := by
  obtain ⟨s, hs, hsep, hcover⟩ := exists_finite_separated_net hS ha
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, _⟩ := hcover x hx
  exact ⟨s, ⟨y, hy⟩, hs, hsep, hcover⟩

/-- A compact Euclidean set has an actual finite net whose radius-`4a`
supports split into a dimension-only number of disjoint layers. The net,
separation, neighborhood count and coloring are all constructed here. -/
theorem exists_euclidean_net_and_layers (d : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
      (↑s : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧
      (∀ x ∈ S, ∃ y ∈ s, dist x y < a) ∧
      ∃ layers : Fin (packingBound d 8) → Finset s,
        (∀ v : s, ∃! i, v ∈ layers i) ∧
        ∀ i, ∀ v ∈ layers i, ∀ w ∈ layers i, v ≠ w →
          Disjoint (Metric.ball (v : EuclideanSpace ℝ (Fin d)) (4 * a))
            (Metric.ball (w : EuclideanSpace ℝ (Fin d)) (4 * a)) := by
  classical
  obtain ⟨s, hs, hsep, hcover⟩ := exists_finite_separated_net hS ha
  refine ⟨s, hs, hsep, hcover, ?_⟩
  let p : s → EuclideanSpace ℝ (Fin d) := Subtype.val
  have hsep' : ∀ v w : s, v ≠ w → a ≤ dist (p v) (p w) := by
    intro v w hvw
    exact hsep v v.property w w.property (fun h => hvw (Subtype.ext h))
  have hball : ∀ v : s,
      (Finset.univ.filter (fun w => dist (p v) (p w) < 8 * a)).card ≤ packingBound d 8 :=
    euclidean_close_filter_card_le_packingBound d p ha (by norm_num) le_rfl hsep'
  obtain ⟨layers, hpartition, hdisjoint⟩ :=
    exists_disjoint_ball_layers p (show 0 < 8 * a by positivity) hball
  refine ⟨layers, hpartition, ?_⟩
  have hscale : (8 : ℝ) * a / 2 = 4 * a := by ring
  simpa only [hscale] using hdisjoint

end ExtendibilityPaper.Geometry
