import ExtendibilityPaper.Geometry.TameGrowthCircuit
import ExtendibilityPaper.Geometry.TameGrowthGraphMargins

/-!
# Gates constructed from two graph sheets over a patch

The support consists of the region between two restricted graph sheets and
radius-`r` neighborhoods of those sheets. The input is the lower neighborhood;
the output removes the upper neighborhood from the support. Slope-one bounds
prove the manuscript's two-radius safety margins. Agreement of the heights
off the patch supplies the no-growth condition outside this gate.

These are concrete geometric gates. Identification with the manuscript's
standard sphere configurations `Lambda` requires a separate topological
argument and is not asserted here.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

namespace Gate

/-- Build a local replacement gate from a filling region, a required input,
and a forbidden output. All three sets are included in its support. -/
def replacement (between input forbidden : Set X) : Gate X where
  support := (between ∪ input) ∪ forbidden
  input := input
  output := ((between ∪ input) ∪ forbidden) \ forbidden
  input_subset := fun _ hx ↦ Or.inl (Or.inr hx)
  output_subset := fun _ hx ↦ hx.1

/-- Concrete sufficient conditions for the three gate transformation clauses. -/
theorem replacement_transforms {between input forbidden Y Y' : Set X}
    (hin : input ⊆ Y) (havoid : Disjoint Y' forbidden)
    (hnew : Y' \ Y ⊆ between) :
    (replacement between input forbidden).Transforms Y Y' := by
  refine ⟨hin, ?_, ?_⟩
  · rintro x ⟨hx,hg⟩
    exact ⟨hg,fun hf ↦ Set.disjoint_left.mp havoid hx hf⟩
  · rintro x ⟨hx,hg⟩
    refine ⟨?_,hg⟩
    by_contra hy
    exact hg (Or.inl (Or.inl (hnew ⟨hx,hy⟩)))

end Gate

namespace TameGrowth

variable {X : Type*}

/-- A graph sheet restricted to the actual gate patch. -/
def graphSheet (U : Set X) (h : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ U ∧ p.2 = h p.1}

/-- The part of the upper subgraph strictly above the lower graph, over `U`. -/
def graphBand (U : Set X) (lower upper : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ U ∧ lower p.1 < p.2 ∧ p.2 ≤ upper p.1}

theorem graphBand_subset_patch (U : Set X) (lower upper : X → ℝ) :
    graphBand U lower upper ⊆ U ×ˢ Set.univ := fun _ hp ↦ ⟨hp.1,Set.mem_univ _⟩

theorem graphBand_eq_subgraph_difference (U : Set X) (lower upper : X → ℝ) :
    graphBand U lower upper = (U ×ˢ Set.univ) ∩ (subgraph upper \ subgraph lower) := by
  ext p
  simp only [graphBand, subgraph, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_prod, Set.mem_univ, and_true, Set.mem_sdiff, not_le]
  tauto

theorem graphSheet_subset_subgraph (U : Set X) (h : X → ℝ) :
    graphSheet U h ⊆ subgraph h := by
  intro p hp
  exact hp.2.le

/-- Agreement off `U` ensures that every newly added point is in the band
inside `U`; the two vertical safety margins only remove more points. -/
theorem buffered_new_points_subset_graphBand {U : Set X} {lower upper : X → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hoff : ∀ x ∉ U, lower x = upper x) :
    subgraph (fun x ↦ upper x - 2*r) \ subgraph (fun x ↦ lower x + 2*r) ⊆
      graphBand U lower upper := by
  rintro p ⟨hp,hnp⟩
  change p.2 ≤ upper p.1 - 2*r at hp
  change ¬ p.2 ≤ lower p.1 + 2*r at hnp
  have hgt : lower p.1 + 2*r < p.2 := lt_of_not_ge hnp
  refine ⟨?_,by linarith,by linarith⟩
  by_contra hU
  have heq := hoff p.1 hU
  linarith

variable [PseudoMetricSpace X]

/-- The graph-patch gate uses only the two restricted sheets and the band
between them, never the unbounded full sheets. -/
def graphGate (U : Set X) (lower upper : X → ℝ) (r : ℝ) : Gate (X × ℝ) :=
  Gate.replacement (graphBand U lower upper)
    (Metric.thickening r (graphSheet U lower))
    (Metric.thickening r (graphSheet U upper))

/-- The lower sheet neighborhood fits inside the upper-buffered lower subgraph. -/
theorem lower_neighborhood_subset_buffered_subgraph {U : Set X} {lower : X → ℝ}
    (hlower : LipschitzWith 1 lower) (r : ℝ) :
    Metric.thickening r (graphSheet U lower) ⊆ subgraph (fun x ↦ lower x + 2*r) := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := Metric.mem_thickening_iff.mp hp
  have h := height_le_of_mem_subgraph_of_dist_le hlower
    (graphSheet_subset_subgraph U lower hq) hpq.le
  change p.2 ≤ lower p.1 + 2*r
  norm_num at h
  exact h

/-- The lower-buffered upper subgraph avoids the open upper sheet neighborhood. -/
theorem buffered_subgraph_disjoint_upper_neighborhood {U : Set X} {upper : X → ℝ}
    (hupper : LipschitzWith 1 upper) (r : ℝ) :
    Disjoint (subgraph (fun x ↦ upper x - 2*r))
      (Metric.thickening r (graphSheet U upper)) := by
  apply Set.disjoint_left.mpr
  intro p hp hpnear
  obtain ⟨q,hq,hpq⟩ := Metric.mem_thickening_iff.mp hpnear
  have hdist := graphResidual_abs_sub_le hupper p q
  change p.2 ≤ upper p.1 - 2*r at hp
  have hq' : q.2 = upper q.1 := hq.2
  have hlo := neg_abs_le (graphResidual upper p - graphResidual upper q)
  simp only [graphResidual, NNReal.coe_one] at hdist hlo
  rw [hq'] at hdist hlo
  linarith

/-- The constructed graph gate transforms the actual buffered subgraphs.
The result in fact allows unordered heights: if they cross, the extra
operation merely shrinks the region. Ordered heights are its growth case. -/
theorem graphGate_transforms_buffered_subgraphs {U : Set X} {lower upper : X → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hlower : LipschitzWith 1 lower)
    (hupper : LipschitzWith 1 upper) (hoff : ∀ x ∉ U, lower x = upper x) :
    (graphGate U lower upper r).Transforms
      (subgraph (fun x ↦ lower x + 2*r))
      (subgraph (fun x ↦ upper x - 2*r)) :=
  Gate.replacement_transforms
    (lower_neighborhood_subset_buffered_subgraph hlower r)
    (buffered_subgraph_disjoint_upper_neighborhood hupper r)
    (buffered_new_points_subset_graphBand hr hoff)

/-- Enlarging the available region or reducing the requested output preserves
the explicit graph gate transformation. -/
theorem graphGate_transforms {U : Set X} {lower upper : X → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hlower : LipschitzWith 1 lower) (hupper : LipschitzWith 1 upper)
    (hoff : ∀ x ∉ U, lower x = upper x) {Y Y' : Set (X × ℝ)}
    (hY : subgraph (fun x ↦ lower x + 2*r) ⊆ Y)
    (hY' : Y' ⊆ subgraph (fun x ↦ upper x - 2*r)) :
    (graphGate U lower upper r).Transforms Y Y' :=
  (graphGate_transforms_buffered_subgraphs hr hlower hupper hoff).mono hY hY'

/-- Horizontally, the gate remains in the radius-`r` thickening of its patch. -/
theorem graphGate_support_subset_patch_thickening (U : Set X) (lower upper : X → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (graphGate U lower upper r).support ⊆ Metric.thickening r U ×ˢ Set.univ := by
  have hs (h : X → ℝ) : Metric.thickening r (graphSheet U h) ⊆
      Metric.thickening r U ×ˢ Set.univ := by
    intro p hp
    obtain ⟨q,hq,hpq⟩ := Metric.mem_thickening_iff.mp hp
    refine ⟨Metric.mem_thickening_iff.mpr ⟨q.1,hq.1,?_⟩,Set.mem_univ _⟩
    exact lt_of_le_of_lt (le_max_left _ _ : dist p.1 q.1 ≤ dist p q) hpq
  intro p hp
  rcases hp with (hband | hlo) | hhi
  · exact ⟨Metric.mem_thickening_iff.mpr ⟨p.1,hband.1,by simpa using hr⟩,
      Set.mem_univ _⟩
  · exact hs lower hlo
  · exact hs upper hhi

/-- Bounded patch and height data give a genuine ambient support bound.
The product carries its standard maximum metric. -/
theorem graphGate_support_subset_closedBall {U : Set X} {lower upper : X → ℝ}
    {r R H : ℝ} (hr : 0 ≤ r) {c : X} {t : ℝ}
    (hU : U ⊆ Metric.closedBall c R)
    (hlower : ∀ x ∈ U, |lower x - t| ≤ H)
    (hupper : ∀ x ∈ U, |upper x - t| ≤ H) :
    (graphGate U lower upper r).support ⊆ Metric.closedBall (c,t) (max R H + r) := by
  have hs (h : X → ℝ) (hh : ∀ x ∈ U, |h x - t| ≤ H) :
      graphSheet U h ⊆ Metric.closedBall (c,t) (max R H) := by
    intro p hp
    change max (dist p.1 c) (dist p.2 t) ≤ max R H
    apply max_le
    · exact (hU hp.1).trans (le_max_left _ _)
    · rw [Real.dist_eq, hp.2]
      exact (hh p.1 hp.1).trans (le_max_right _ _)
  have hn (h : X → ℝ) (hh : ∀ x ∈ U, |h x - t| ≤ H) :
      Metric.thickening r (graphSheet U h) ⊆
        Metric.closedBall (c,t) (max R H + r) := by
    intro p hp
    obtain ⟨q,hq,hpq⟩ := Metric.mem_thickening_iff.mp hp
    have hqc : dist q (c,t) ≤ max R H := hs h hh hq
    change dist p (c,t) ≤ max R H + r
    have ht := dist_triangle p q (c,t)
    linarith
  intro p hp
  rcases hp with (hband | hlo) | hhi
  · have hlo := (abs_le.mp (hlower p.1 hband.1)).1
    have hhi := (abs_le.mp (hupper p.1 hband.1)).2
    have hpheight : |p.2 - t| ≤ H := abs_le.mpr ⟨by linarith [hband.2.1],
      by linarith [hband.2.2]⟩
    change max (dist p.1 c) (dist p.2 t) ≤ max R H + r
    apply le_trans (max_le ((hU hband.1).trans (le_max_left R H))
      (show dist p.2 t ≤ max R H by
        rw [Real.dist_eq]
        exact hpheight.trans (le_max_right R H)))
    linarith
  · exact hn lower hlower hlo
  · exact hn upper hupper hhi

end TameGrowth

end ExtendibilityPaper.Geometry
