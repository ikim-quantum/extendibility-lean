import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Bounded overlap gives finitely many independent geometric layers

This proves the finite-vertex form of manuscript Lemma `gcirc2`, and the
coloring implication of Lemma `gcirc1`. A bound on the number of points in a
radius-`b` ball (including its centre) yields that many `b`-separated layers.
The geometric packing estimate that supplies the bound is a separate input.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

open Finset

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite greedy coloring: fewer than `n` neighbors per vertex suffice for
`n` colors. The statement also handles an empty vertex set and `n = 0`. -/
theorem colorable_of_degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hdegree : ∀ v, G.degree v < n) : G.Colorable n := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let := h
    exact SimpleGraph.Colorable.of_isEmpty n
  | inr h =>
    let := h
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hdegree (Classical.arbitrary V))
    have extend (s : Finset V) :
        ∃ c : V → Fin n, ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ ↦ ⟨0, hn⟩, by simp⟩
      | @insert v s hv ih =>
        obtain ⟨c, hc⟩ := ih
        have hcard : (G.neighborFinset v |>.image c).card < Fintype.card (Fin n) := by
          calc
            _ ≤ (G.neighborFinset v).card := Finset.card_image_le
            _ = G.degree v := G.card_neighborFinset_eq_degree v
            _ < n := hdegree v
            _ = _ := (Fintype.card_fin n).symm
        have hcard' : (G.neighborFinset v |>.image c).card <
            (Finset.univ : Finset (Fin n)).card := by simpa using hcard
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
        refine ⟨Function.update c v k, ?_⟩
        intro x hx y hy hxy
        by_cases hxv : x = v
        · subst x
          have hyv : y ≠ v := fun h ↦ G.ne_of_adj hxy h.symm
          have hky : k ≠ c y := by
            intro heq
            apply hk
            rw [heq]
            exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset v y).mpr hxy, rfl⟩
          simpa [Function.update, hyv] using hky
        · by_cases hyv : y = v
          · subst y
            have hkx : k ≠ c x := by
              intro heq
              apply hk
              rw [heq]
              exact Finset.mem_image.mpr
                ⟨x, (G.mem_neighborFinset v x).mpr hxy.symm, rfl⟩
            simpa [Function.update, hxv] using hkx.symm
          · have hxs : x ∈ s := (Finset.mem_insert.mp hx).resolve_left hxv
            have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hyv
            simpa [Function.update, hxv, hyv] using hc x hxs y hys hxy
    obtain ⟨c, hc⟩ := extend Finset.univ
    exact ⟨SimpleGraph.Coloring.mk c (fun {v w} hvw ↦ hc v (by simp) w (by simp) hvw)⟩

/-- Manuscript Lemma `gcirc2` for a finite graph. Positivity avoids the
truncated-subtraction edge case `0 - 1 = 0` in natural numbers. -/
theorem colorable_of_degree_le_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 0 < n) (hdegree : ∀ v, G.degree v ≤ n - 1) : G.Colorable n := by
  apply colorable_of_degree_lt G
  intro v
  have := hdegree v
  omega

/-- A proper finite coloring yields independent layers and assigns every
vertex to exactly one layer; unused colors correspond to empty layers. -/
theorem exists_independent_layers (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hdegree : ∀ v, G.degree v < n) :
    ∃ layers : Fin n → Finset V,
      (∀ v, ∃! i, v ∈ layers i) ∧
      ∀ i, G.IsIndepSet (layers i : Set V) := by
  classical
  obtain ⟨c⟩ := colorable_of_degree_lt G hdegree
  refine ⟨fun i ↦ Finset.univ.filter (fun v ↦ c v = i), ?_, ?_⟩
  · intro v
    refine ⟨c v, by simp, ?_⟩
    intro i hi
    simpa using (Finset.mem_filter.mp hi).2.symm
  · intro i v hv w hw hvw hadj
    exact c.valid hadj ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)

end Graph

section Metric

variable {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]

/-- The finite proximity graph joins distinct indices whose centres are closer
than `b`. Repeated centres are permitted and count with their multiplicity. -/
def proximityGraph (p : V → X) (b : ℝ) : SimpleGraph V where
  Adj v w := v ≠ w ∧ dist (p v) (p w) < b
  symm := ⟨fun v w h ↦ ⟨h.1.symm, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨fun v h ↦ h.1 rfl⟩

/-- If each open radius-`b` ball contains at most `N` indexed centres,
including its own centre, there is a coloring by `Fin N` such that distinct
centres with the same color are at distance at least `b`. -/
theorem exists_separated_coloring (p : V → X) {b : ℝ} (hb : 0 < b) {N : ℕ}
    (hball : ∀ v, (Finset.univ.filter (fun w ↦ dist (p v) (p w) < b)).card ≤ N) :
    ∃ color : V → Fin N, ∀ v w, v ≠ w → color v = color w → b ≤ dist (p v) (p w) := by
  classical
  let G := proximityGraph p b
  have hdegree : ∀ v, G.degree v < N := by
    intro v
    let ball := Finset.univ.filter (fun w ↦ dist (p v) (p w) < b)
    have hv : v ∈ ball := by simp [ball, hb]
    have heq : G.neighborFinset v = ball.erase v := by
      ext w
      rw [G.mem_neighborFinset v w]
      simp [G, proximityGraph, ball, ne_comm]
    have hcard := Finset.card_erase_add_one hv
    have hbound := hball v
    rw [← G.card_neighborFinset_eq_degree v, heq]
    change ball.card ≤ N at hbound
    omega
  obtain ⟨c⟩ := colorable_of_degree_lt G hdegree
  refine ⟨c, ?_⟩
  intro v w hvw hcolor
  by_contra hdist
  exact c.valid (show G.Adj v w from ⟨hvw, lt_of_not_ge hdist⟩) hcolor

/-- The separated colors, as an actual partition into finite layers. -/
theorem exists_separated_layers (p : V → X) {b : ℝ} (hb : 0 < b) {N : ℕ}
    (hball : ∀ v, (Finset.univ.filter (fun w ↦ dist (p v) (p w) < b)).card ≤ N) :
    ∃ layers : Fin N → Finset V,
      (∀ v, ∃! i, v ∈ layers i) ∧
      ∀ i, ∀ v ∈ layers i, ∀ w ∈ layers i, v ≠ w → b ≤ dist (p v) (p w) := by
  classical
  obtain ⟨c, hc⟩ := exists_separated_coloring p hb hball
  refine ⟨fun i ↦ Finset.univ.filter (fun v ↦ c v = i), ?_, ?_⟩
  · intro v
    refine ⟨c v, by simp, ?_⟩
    intro i hi
    simpa using (Finset.mem_filter.mp hi).2.symm
  · intro i v hv w hw hvw
    exact hc v w hvw ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)

/-- Gates supported in open balls of radius `b / 2` are pairwise disjoint
within each layer produced from the local radius-`b` overlap bound. -/
theorem exists_disjoint_ball_layers (p : V → X) {b : ℝ} (hb : 0 < b) {N : ℕ}
    (hball : ∀ v, (Finset.univ.filter (fun w ↦ dist (p v) (p w) < b)).card ≤ N) :
    ∃ layers : Fin N → Finset V,
      (∀ v, ∃! i, v ∈ layers i) ∧
      ∀ i, ∀ v ∈ layers i, ∀ w ∈ layers i, v ≠ w →
        Disjoint (Metric.ball (p v) (b / 2)) (Metric.ball (p w) (b / 2)) := by
  obtain ⟨layers, hpartition, hseparated⟩ := exists_separated_layers p hb hball
  refine ⟨layers, hpartition, ?_⟩
  intro i v hv w hw hvw
  apply Metric.ball_disjoint_ball
  have := hseparated i v hv w hw hvw
  linarith

end Metric

end ExtendibilityPaper.Geometry
