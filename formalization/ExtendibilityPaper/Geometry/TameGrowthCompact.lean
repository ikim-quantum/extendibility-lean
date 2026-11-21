import ExtendibilityPaper.Geometry.TameGrowthNet
import ExtendibilityPaper.Geometry.TameGrowthWeights

/-!
# Concrete dimension-bounded growth data on compact Euclidean subsets

This assembles the constructed net, the volume packing estimate, finite graph
coloring and explicit tent normalization. No covering, packing, coloring or
partition-of-unity existence is assumed. Immersed source regions will use the
local-isometry variant of the packing bound to obtain the same construction.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.TameGrowth

open Finset Metric

/-- Every compact Euclidean subset admits separated centers, uniformly many
colors with disjoint enlarged support balls, and a normalized partition whose
cumulative color sums have a dimension-only Lipschitz constant. -/
theorem exists_compact_colored_partition (d : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset S, ∃ color : s → Fin (packingBound d 8),
      (∀ x : S, ∃ i : s, dist x (i : S) < a) ∧
      (∀ i j : s, i ≠ j → a ≤ dist (i : S) (j : S)) ∧
      (∀ i j : s, i ≠ j → color i = color j →
        Disjoint (ball ((i : S) : EuclideanSpace ℝ (Fin d)) (4*a))
          (ball ((j : S) : EuclideanSpace ℝ (Fin d)) (4*a))) ∧
      (∀ x : S, ∑ k ∈ range (packingBound d 8),
        layerWeight (fun i : s => (i : S)) (2*a) color k x = 1) ∧
      (∀ k : ℕ, ∀ x y : S,
        |(∑ j ∈ range k, layerWeight (fun i : s => (i : S)) (2*a) color j x) -
          (∑ j ∈ range k, layerWeight (fun i : s => (i : S)) (2*a) color j y)| ≤
          (4 * (packingBound d 2 : ℝ) / a) * dist x y) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨s, _, hsep, hcover⟩ := exists_finite_separated_net
    (X := S) isCompact_univ ha
  let p : s → S := Subtype.val
  let pE : s → EuclideanSpace ℝ (Fin d) := fun i => (i : S)
  have hsep' : ∀ i j : s, i ≠ j → a ≤ dist (pE i) (pE j) := by
    intro i j hij
    exact hsep i i.property j j.property (fun h => hij (Subtype.ext h))
  have hcover' : ∀ x : S, ∃ i : s, dist x (p i) ≤ (2*a)/2 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hcover x (Set.mem_univ x)
    exact ⟨⟨y,hy⟩, by change dist x y ≤ _; linarith⟩
  have hnear : ∀ i : s,
      (univ.filter (fun j => dist (pE i) (pE j) < 8*a)).card ≤ packingBound d 8 :=
    euclidean_close_filter_card_le_packingBound d pE ha (by norm_num) le_rfl hsep'
  obtain ⟨color, hcolor⟩ := exists_separated_coloring pE
    (show 0 < 8*a by positivity) hnear
  have hoverlap : ∀ x : S, (activeCenters p (2*a) x).card ≤ packingBound d 2 := by
    intro x
    apply euclidean_index_card_le_packingBound d _ pE x.val ha (by norm_num) le_rfl
    · intro i hi
      have hh := (mem_filter.mp hi).2
      change dist x (p i) < 2*a at hh
      exact (dist_comm (pE i) x.val).trans_le hh.le
    · intro i hi j hj hij
      exact hsep' i j hij
  refine ⟨s, color, ?_, hsep', ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := hcover x (Set.mem_univ x)
    exact ⟨⟨y,hy⟩, hxy⟩
  · intro i j hij hc
    apply ball_disjoint_ball
    have hh := hcolor i j hij hc
    linarith
  · intro x
    exact sum_layerWeight_all p (by positivity) color x (hcover' x)
  · intro k x y
    have h := partial_layerWeight_abs_sub_le p (show 0 < 2*a by positivity)
      color hcover' hoverlap k x y
    convert h using 1 <;> ring

end ExtendibilityPaper.Geometry.TameGrowth
