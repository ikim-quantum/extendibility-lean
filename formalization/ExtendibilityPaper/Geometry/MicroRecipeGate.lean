import ExtendibilityPaper.Geometry.MicroRecipe
import ExtendibilityPaper.Geometry.TameGrowthGraphGate

/-!
# The geometric gate of a microscopic recipe

The literal BCDE partition yields input BE and output BC. For graph recipes,
the gate agrees with replacement across the graph band, because its upper
face is already contained in the positive-radius forbidden neighborhood.
Neighborhoods here always use the physical target metric.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

private theorem gate_ext {X : Type*} {g h : Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input)
    (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

namespace Configuration

variable {X : Type*}

theorem input_subset_support (q : Configuration X) : q.input ⊆ q.support := by
  intro x hx
  simp only [input, support, Set.mem_union] at *
  tauto

theorem output_subset_support (q : Configuration X) : q.output ⊆ q.support := by
  intro x hx
  exact Or.inl (Or.inl hx)

theorem output_eq_support_sdiff_discardedSide (q : Configuration X) :
    q.output = q.support \ q.discardedSide := by
  ext x
  have hBD : x ∈ q.B → x ∉ q.D := fun hb hd => Set.disjoint_left.mp q.disjoint_BD hb hd
  have hBE : x ∈ q.B → x ∉ q.E := fun hb he => Set.disjoint_left.mp q.disjoint_BE hb he
  have hCD : x ∈ q.C → x ∉ q.D := fun hc hd => Set.disjoint_left.mp q.disjoint_CD hc hd
  have hCE : x ∈ q.C → x ∉ q.E := fun hc he => Set.disjoint_left.mp q.disjoint_CE hc he
  simp only [output, support, discardedSide, Set.mem_union, Set.mem_sdiff]
  tauto

/-- The geometric gate represented by a four-region microscopic recipe. -/
def toGate (q : Configuration X) : Gate X where
  support := q.support
  input := q.input
  output := q.output
  input_subset := q.input_subset_support
  output_subset := q.output_subset_support

/-- The four manuscript monotonicity inclusions also strengthen geometric
gate transformations themselves. -/
theorem Stronger.transforms {p q : Configuration X} (h : p.Stronger q)
    {Y Y' : Set X} (hq : q.toGate.Transforms Y Y') :
    p.toGate.Transforms Y Y' := by
  refine ⟨h.input_subset.trans hq.1, ?_, ?_⟩
  · rintro x ⟨hx, hp⟩
    have ho : x ∈ q.output := hq.2.1 ⟨hx, h.support_subset hp⟩
    rw [output_eq_support_sdiff_discardedSide] at ho
    change x ∈ p.output
    rw [output_eq_support_sdiff_discardedSide]
    exact ⟨hp, fun hd => ho.2 (h.discarded_subset hd)⟩
  · rintro x ⟨hx, hp⟩
    refine ⟨?_, hp⟩
    by_cases hqS : x ∈ q.support
    · have ho : x ∈ q.B ∪ q.C := hq.2.1 ⟨hx, hqS⟩
      rcases ho with hb | hc
      · exact hq.1 (Or.inl hb)
      · exact (hp (Or.inl (Or.inl (Or.inr (h.interior_subset hc))))).elim
    · exact (hq.2.2 ⟨hx, hqS⟩).1

end Configuration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace GraphLens

omit [NormedSpace ℝ E] in
theorem interior_subset_graphBand (g : GraphLens E) :
    g.interior ⊆ TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper := by
  intro p hp
  exact ⟨by simpa using hp.1.le, hp.2.1, hp.2.2.le⟩

omit [NormedSpace ℝ E] in
theorem graphBand_subset_interior_union_upperSheet (g : GraphLens E) :
    TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ⊆
      g.interior ∪ g.upperSheet := by
  intro p hp
  have hx : ‖p.1‖ ≤ 1 := by simpa using hp.1
  by_cases hu : p.2 = g.upper p.1
  · exact Or.inr ⟨hx, hu⟩
  · have hi : ‖p.1‖ < 1 := by
      by_contra h
      have he := g.boundary_eq p.1 (le_antisymm hx (le_of_not_gt h))
      linarith [hp.2.1, hp.2.2]
    exact Or.inl ⟨hi, hp.2.1, lt_of_le_of_ne hp.2.2 hu⟩

/-- The output is exactly the filled support after removing the upper sheet
neighborhood. This matches the geometric gate definition in the manuscript. -/
theorem configuration_toGate_eq_replacement (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) :
    (g.configuration f center r a).toGate =
      Gate.replacement (g.physicalInterior f center r)
        (Metric.thickening a (g.physicalLower f center r))
        (Metric.thickening a (g.physicalUpper f center r)) := by
  apply gate_ext
  · exact g.configuration_support f center r a
  · exact g.configuration_input f center r a
  · change (g.configuration f center r a).output = _
    rw [Configuration.output_eq_support_sdiff_discardedSide,
      configuration_support, configuration_discardedSide]
    rfl

/-- The closed upper face in the growth construction is absorbed by the
forbidden neighborhood; its choice does not change the physical gate. -/
theorem configuration_toGate_eq_graphBand (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (g.configuration f center r a).toGate =
      Gate.replacement
        (physicalMap f center r ''
          TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper)
        (Metric.thickening a (g.physicalLower f center r))
        (Metric.thickening a (g.physicalUpper f center r)) := by
  have hI : g.physicalInterior f center r ⊆ physicalMap f center r ''
      TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper :=
    Set.image_mono g.interior_subset_graphBand
  have hB : physicalMap f center r ''
      TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ⊆
      g.physicalInterior f center r ∪ Metric.thickening a (g.physicalUpper f center r) := by
    rintro x ⟨p, hp, rfl⟩
    rcases g.graphBand_subset_interior_union_upperSheet hp with hp | hp
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr (Metric.mem_thickening_iff.mpr
        ⟨physicalMap f center r p, ⟨p, hp, rfl⟩, by simpa using ha⟩)
  rw [configuration_toGate_eq_replacement]
  have hs : (g.physicalInterior f center r ∪
      Metric.thickening a (g.physicalLower f center r)) ∪
      Metric.thickening a (g.physicalUpper f center r) =
      (physicalMap f center r ''
        TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ∪
      Metric.thickening a (g.physicalLower f center r)) ∪
      Metric.thickening a (g.physicalUpper f center r) := by
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · exact Or.inl (Or.inl (hI hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · rintro ((hx | hx) | hx)
      · rcases hB hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  apply gate_ext
  · exact hs
  · rfl
  · exact congrArg (fun S => S \ Metric.thickening a (g.physicalUpper f center r)) hs

end GraphLens

end ExtendibilityPaper.Geometry.MicroRecipe
