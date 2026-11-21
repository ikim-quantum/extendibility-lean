import ExtendibilityPaper.Geometry.MicroRecipeBounds

/-!
# Stability of the actual graph configurations

Uniform perturbations of the two heights by at most `δ` move the physical
sheets by at most `rδ`. Enlarging the original sheet neighborhoods by this
amount gives all four region inclusions in manuscript equation `g_mono`.
The interior comparison uses the literal height-defined lens, not an assumed
comparison of enclosed sets or a linking-degree axiom.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem physicalMap_same_base_dist_le (f : GraphFrame E F) (center : F)
    (r : ℝ) (hr : 0 ≤ r) (x : E) (s t δ : ℝ) (hst : |s - t| ≤ δ) :
    dist (physicalMap f center r (x, s)) (physicalMap f center r (x, t)) ≤ r * δ := by
  have h := physicalMap_dist_le f center r (x, s) (x, t)
  simp only [dist_self, zero_add, abs_of_nonneg hr] at h
  exact h.trans (mul_le_mul_of_nonneg_left hst hr)

omit [NormedSpace ℝ F] in
private theorem mem_expanded_thickening {S : Set F} {x y : F} {a d : ℝ}
    (hy : y ∈ S) (hd : dist x y ≤ d) (ha : 0 < a) :
    x ∈ Metric.thickening (a + d) S :=
  Metric.mem_thickening_iff.mpr ⟨y, hy, hd.trans_lt (by linarith)⟩

theorem lower_thickening_subset_of_height_close (g ĝ : GraphLens E)
    (f : GraphFrame E F) (center : F) (r a δ : ℝ) (hr : 0 ≤ r)
    (hclose : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.lower x - g.lower x| ≤ δ) :
    Metric.thickening a (ĝ.physicalLower f center r) ⊆
      Metric.thickening (a + r * δ) (g.physicalLower f center r) := by
  intro z hz
  obtain ⟨_, ⟨p, hp, rfl⟩, hzp⟩ := Metric.mem_thickening_iff.mp hz
  refine Metric.mem_thickening_iff.mpr
    ⟨physicalMap f center r (p.1, g.lower p.1),
      ⟨(p.1, g.lower p.1), ⟨hp.1, rfl⟩, rfl⟩, ?_⟩
  have hd : dist (physicalMap f center r p)
      (physicalMap f center r (p.1, g.lower p.1)) ≤ r * δ := by
    apply physicalMap_same_base_dist_le f center r hr
    rw [hp.2]
    exact hclose p.1 hp.1
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hzp hd)

theorem upper_thickening_subset_of_height_close (g ĝ : GraphLens E)
    (f : GraphFrame E F) (center : F) (r a δ : ℝ) (hr : 0 ≤ r)
    (hclose : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.upper x - g.upper x| ≤ δ) :
    Metric.thickening a (ĝ.physicalUpper f center r) ⊆
      Metric.thickening (a + r * δ) (g.physicalUpper f center r) := by
  intro z hz
  obtain ⟨_, ⟨p, hp, rfl⟩, hzp⟩ := Metric.mem_thickening_iff.mp hz
  refine Metric.mem_thickening_iff.mpr
    ⟨physicalMap f center r (p.1, g.upper p.1),
      ⟨(p.1, g.upper p.1), ⟨hp.1, rfl⟩, rfl⟩, ?_⟩
  have hd : dist (physicalMap f center r p)
      (physicalMap f center r (p.1, g.upper p.1)) ≤ r * δ := by
    apply physicalMap_same_base_dist_le f center r hr
    rw [hp.2]
    exact hclose p.1 hp.1
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hzp hd)

/-- The original interior outside the enlarged sheet neighborhoods remains
strictly between the perturbed heights. -/
theorem configuration_C_subset_of_height_close (g ĝ : GraphLens E)
    (f : GraphFrame E F) (center : F) (r a δ : ℝ) (hr : 0 ≤ r) (ha : 0 < a)
    (hlower : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.lower x - g.lower x| ≤ δ)
    (hupper : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.upper x - g.upper x| ≤ δ) :
    (g.configuration f center r (a + r * δ)).C ⊆ (ĝ.configuration f center r a).C := by
  intro z hz
  change z ∈ g.physicalInterior f center r ∧
    z ∉ Metric.thickening (a + r * δ) (g.physicalLower f center r) ∪
      Metric.thickening (a + r * δ) (g.physicalUpper f center r) at hz
  obtain ⟨p, hp, rfl⟩ := hz.1
  have hl : ĝ.lower p.1 < p.2 := by
    by_contra h
    have hle : p.2 ≤ ĝ.lower p.1 := le_of_not_gt h
    have hh : |p.2 - g.lower p.1| ≤ δ := by
      rw [abs_of_pos (sub_pos.mpr hp.2.1)]
      have hc := (abs_le.mp (hlower p.1 hp.1.le)).2
      linarith
    apply hz.2
    left
    exact mem_expanded_thickening
      (S := g.physicalLower f center r)
      ⟨(p.1, g.lower p.1), ⟨hp.1.le, rfl⟩, rfl⟩
      (physicalMap_same_base_dist_le f center r hr p.1 p.2 (g.lower p.1) δ hh) ha
  have hu : p.2 < ĝ.upper p.1 := by
    by_contra h
    have hle : ĝ.upper p.1 ≤ p.2 := le_of_not_gt h
    have hh : |p.2 - g.upper p.1| ≤ δ := by
      rw [abs_of_neg (sub_neg.mpr hp.2.2)]
      have hc := (abs_le.mp (hupper p.1 hp.1.le)).1
      linarith
    apply hz.2
    right
    exact mem_expanded_thickening
      (S := g.physicalUpper f center r)
      ⟨(p.1, g.upper p.1), ⟨hp.1.le, rfl⟩, rfl⟩
      (physicalMap_same_base_dist_le f center r hr p.1 p.2 (g.upper p.1) δ hh) ha
  refine ⟨⟨p, ⟨hp.1, hl, hu⟩, rfl⟩, ?_⟩
  intro hbad
  apply hz.2
  rcases hbad with hbad | hbad
  · exact Or.inl (lower_thickening_subset_of_height_close g ĝ f center r a δ hr hlower hbad)
  · exact Or.inr (upper_thickening_subset_of_height_close g ĝ f center r a δ hr hupper hbad)

/-- New interior points outside the old lens are absorbed by an enlarged old
sheet neighborhood. -/
theorem perturbedInterior_subset_of_height_close (g ĝ : GraphLens E)
    (f : GraphFrame E F) (center : F) (r a δ : ℝ) (hr : 0 ≤ r) (ha : 0 < a)
    (hlower : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.lower x - g.lower x| ≤ δ)
    (hupper : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.upper x - g.upper x| ≤ δ) :
    ĝ.physicalInterior f center r ⊆ g.physicalInterior f center r ∪
      Metric.thickening (a + r * δ) (g.physicalLower f center r) ∪
      Metric.thickening (a + r * δ) (g.physicalUpper f center r) := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hl : g.lower p.1 < p.2
  · by_cases hu : p.2 < g.upper p.1
    · exact Or.inl (Or.inl ⟨p, ⟨hp.1, hl, hu⟩, rfl⟩)
    · right
      have hh : |p.2 - g.upper p.1| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hu))]
        have hc := (abs_le.mp (hupper p.1 hp.1.le)).2
        linarith [hp.2.2]
      exact mem_expanded_thickening
        (S := g.physicalUpper f center r)
        ⟨(p.1, g.upper p.1), ⟨hp.1.le, rfl⟩, rfl⟩
        (physicalMap_same_base_dist_le f center r hr p.1 p.2 (g.upper p.1) δ hh) ha
  · left
    right
    have hh : |p.2 - g.lower p.1| ≤ δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hl))]
      have hc := (abs_le.mp (hlower p.1 hp.1.le)).1
      linarith [hp.2.1]
    exact mem_expanded_thickening
      (S := g.physicalLower f center r)
      ⟨(p.1, g.lower p.1), ⟨hp.1.le, rfl⟩, rfl⟩
      (physicalMap_same_base_dist_le f center r hr p.1 p.2 (g.lower p.1) δ hh) ha

/-- Concrete monotonicity under uniformly small graph perturbations.
Nonnegative physical scale suffices. A separate `δ ≥ 0` assumption is
unnecessary: the height bounds already force it at the disk center. -/
theorem configuration_stronger_of_height_close (g ĝ : GraphLens E)
    (f : GraphFrame E F) (center : F) (r a δ : ℝ) (hr : 0 ≤ r) (ha : 0 < a)
    (hlower : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.lower x - g.lower x| ≤ δ)
    (hupper : ∀ x : E, ‖x‖ ≤ 1 → |ĝ.upper x - g.upper x| ≤ δ) :
    Configuration.Stronger (ĝ.configuration f center r a)
      (g.configuration f center r (a + r * δ)) := by
  refine ⟨?_, ?_, configuration_C_subset_of_height_close g ĝ f center r a δ hr ha hlower hupper,
    ?_⟩
  · rw [configuration_input, configuration_input]
    exact lower_thickening_subset_of_height_close g ĝ f center r a δ hr hlower
  · rw [configuration_discardedSide, configuration_discardedSide]
    exact upper_thickening_subset_of_height_close g ĝ f center r a δ hr hupper
  · rw [configuration_support, configuration_support]
    intro z hz
    rcases hz with (hi | hl) | hu
    · exact perturbedInterior_subset_of_height_close g ĝ f center r a δ hr ha hlower hupper hi
    · exact Or.inl (Or.inr
        (lower_thickening_subset_of_height_close g ĝ f center r a δ hr hlower hl))
    · exact Or.inr
        (upper_thickening_subset_of_height_close g ĝ f center r a δ hr hupper hu)

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
