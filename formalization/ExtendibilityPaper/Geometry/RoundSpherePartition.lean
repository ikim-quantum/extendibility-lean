import ExtendibilityPaper.Geometry.RoundSphereTents
import ExtendibilityPaper.Geometry.TameGrowthBilipschitzPacking
import ExtendibilityPaper.Geometry.TameGrowthNormalizedWeights

/-!
# A finite colored coordinate partition on a round sphere

Compactness supplies an actual separated net in the ambient chord metric.
Euclidean packing supplies the overlap and color bounds. Normalizing the
explicit northern-hemisphere tents gives a partition with uniformly
Lipschitz partial sums.
-/

noncomputable section

set_option maxHeartbeats 1600000

open Set Finset Metric

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S a : ℝ}

/-- The concrete coordinate tents attached to a finite family of sphere centers. -/
def tentFamily {I : Type*} (hS : 0 < S) (center : I → Sphere d S) (s : ℝ) :
    I → Sphere d S → ℝ := fun i ↦ tent hS (center i) s

/-- A finite chord-metric net, colored so equal colors have disjoint buffered balls. -/
theorem exists_buffered_net_and_colors (ha : 0 < a) :
    ∃ centers : Finset (Sphere d S), ∃ color : centers → Fin (packingBound d 32),
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → a ≤ dist x y) ∧
      (∀ x : Sphere d S, ∃ y ∈ centers, dist x y < a) ∧
      (∀ x : Sphere d S,
        (centers.filter (fun y ↦ dist x y < 16*a)).card ≤ packingBound d 32) ∧
      (∀ i j : centers, i ≠ j → color i = color j →
        16*a ≤ dist (i : Sphere d S) (j : Sphere d S)) ∧
      ∀ i j : centers, i ≠ j → color i = color j →
        Disjoint (Metric.ball (i : Sphere d S) (8*a))
          (Metric.ball (j : Sphere d S) (8*a)) := by
  classical
  have hcharts : ∀ x ∈ (Set.univ : Set (Sphere d S)),
      ∃ e : Metric.ball x (16*a) → Ambient d, ∃ center : Ambient d,
        (∀ u v, dist u v ≤ 1 * dist (e u) (e v)) ∧
        ∀ u, dist (e u) center ≤ 16*a := by
    intro x _
    refine ⟨fun u ↦ u.val.val, x.val, ?_, ?_⟩
    · intro u v
      simp only [one_mul, Subtype.dist_eq, le_refl]
    · intro u
      exact u.property.le
  obtain ⟨centers, _, hsep, hcover, hcount, ⟨color, hcolor⟩, _⟩ :=
    exists_net_and_layers_of_local_bilipschitz_charts d isCompact_univ ha
      (by positivity : 0 < 16*a) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤32)
      (by nlinarith : 16*a ≤ 32*(a/1)) hcharts
  refine ⟨centers, color, hsep, (fun x ↦ hcover x (mem_univ x)),
    (fun x ↦ hcount x (mem_univ x)), hcolor, ?_⟩
  intro i j hij hc
  apply Metric.ball_disjoint_ball
  linarith [hcolor i j hij hc]

/-- A concrete colored partition on the sphere, with dimension-controlled
overlap and Lipschitz bounds in the ambient chord metric. -/
theorem exists_tent_partition (hS : 0 < S) (ha : 0 < a) (hscale : 2*a ≤ S/5) :
    ∃ centers : Finset (Sphere d S),
    ∃ color : centers → Fin (packingBound d 32),
    let q := tentFamily hS (fun i : centers ↦ (i : Sphere d S)) (2*a)
    (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → a ≤ dist x y) ∧
    (∀ x : Sphere d S, ∃ y ∈ centers, dist x y < a) ∧
    (∀ i j : centers, i ≠ j → color i = color j →
      16*a ≤ dist (i : Sphere d S) (j : Sphere d S)) ∧
    (∀ i j : centers, i ≠ j → color i = color j →
      Disjoint (Metric.ball (i : Sphere d S) (8*a))
        (Metric.ball (j : Sphere d S) (8*a))) ∧
    (∀ i x, 0 ≤ q i x ∧ q i x ≤ 2*a) ∧
    (∀ x, a ≤ weightTotal q x) ∧
    (∀ x, (activeWeights q x).card ≤ packingBound d 32) ∧
    (∀ i, LipschitzWith 1 (q i)) ∧
    (∀ i x, 0 < q i x ↔
      0 < height hS (i : Sphere d S) x ∧
        ‖projection hS (i : Sphere d S) x.val‖ < 2*a) ∧
    (∀ i x, 0 ≤ normalizedWeight q i x ∧ normalizedWeight q i x ≤ 1) ∧
    (∀ x, ∑ i, normalizedWeight q i x = 1) ∧
    (∀ i, Function.support (normalizedWeight q i) = Function.support (q i)) ∧
    ∀ W : Finset centers,
      LipschitzWith ⟨4 * (packingBound d 32 : ℝ) / a, by positivity⟩
        (fun x ↦ ∑ i ∈ W, normalizedWeight q i x) := by
  classical
  obtain ⟨centers, color, hsep, hcover, hcount, hcolor, hdisjoint⟩ :=
    exists_buffered_net_and_colors (d := d) (S := S) ha
  let q := tentFamily hS (fun i : centers ↦ (i : Sphere d S)) (2*a)
  have hnonneg : ∀ i x, 0 ≤ q i x :=
    fun i x ↦ tent_nonneg hS (i : Sphere d S) (2*a) x
  have htotal : ∀ x, a ≤ weightTotal q x := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hcover x
    let i : centers := ⟨y, hy⟩
    have hi : a ≤ q i x := by
      change a ≤ tent hS y (2*a) x
      have h := half_le_tent_of_dist_le_half hS y (by positivity : 0 ≤ 2*a) hscale x
        (by linarith : dist x y ≤ (2*a)/2)
      have hhalf : (2*a)/2 = a := by ring
      simpa only [hhalf] using h
    exact hi.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j x) (Finset.mem_univ i))
  have hoverlap : ∀ x, (activeWeights q x).card ≤ packingBound d 32 := by
    intro x
    calc
      _ ≤ (Finset.univ.filter (fun i : centers ↦ dist x (i : Sphere d S) < 16*a)).card := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have hne : q i x ≠ 0 := (Finset.mem_filter.mp hi).2
        have hp : 0 < q i x := lt_of_le_of_ne (hnonneg i x) (Ne.symm hne)
        have hdist := dist_lt_two_mul_of_tent_pos hS (i : Sphere d S) hp
        linarith
      _ = (centers.filter (fun y ↦ dist x y < 16*a)).card := by
        change (centers.attach.filter (fun i : centers ↦ dist x (i : Sphere d S) < 16*a)).card = _
        rw [Finset.filter_attach (fun y : Sphere d S ↦ dist x y < 16*a) centers,
          Finset.card_map, Finset.card_attach]
      _ ≤ _ := hcount x
  have hLip : ∀ i, LipschitzWith 1 (q i) := by
    intro i
    exact tent_lipschitzWith hS (i : Sphere d S) (by linarith : 2*a ≤ S)
  refine ⟨centers, color, hsep, hcover, hcolor, hdisjoint, ?_, htotal, hoverlap,
    hLip, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    exact ⟨hnonneg i x, tent_le hS (i : Sphere d S) (by positivity) x⟩
  · intro i x
    exact tent_pos_iff hS (i : Sphere d S) (2*a) x
  · intro i x
    exact ⟨normalizedWeight_nonneg q hnonneg i x,
      normalizedWeight_le_one q hnonneg i x (ha.trans_le (htotal x))⟩
  · intro x
    exact sum_normalizedWeight q x (ha.trans_le (htotal x))
  · intro i
    exact support_normalizedWeight q i (fun x ↦ ha.trans_le (htotal x))
  · intro W
    exact normalized_partialSum_lipschitz q ha hnonneg htotal hLip hoverlap W

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundSphere.exists_buffered_net_and_colors,
      ``ExtendibilityPaper.Geometry.RoundSphere.exists_tent_partition] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
