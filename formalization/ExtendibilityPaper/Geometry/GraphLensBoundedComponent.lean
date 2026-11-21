import ExtendibilityPaper.Geometry.MicroRecipeInterior
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The graph lens is precisely the bounded complementary component

Every complementary point outside the strict lens has a vertical ray in
its component, which makes that component unbounded. This argument includes
a zero-dimensional horizontal space: its two exterior components are both
unbounded. No degree or general sphere-separation theorem is assumed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A connected escaping ray forces its containing component to be unbounded. -/
theorem not_isBounded_connectedComponentIn_of_ray
    {Z : Set (E × ℝ)} {p : E × ℝ} (ray : ℝ → E × ℝ)
    (hcontinuous : Continuous ray) (hzero : ray 0 = p)
    (hmem : ∀ t, 0 ≤ t → ray t ∈ Z)
    (hescape : ∀ t, 0 ≤ t → t ≤ dist (ray t) p) :
    ¬ Bornology.IsBounded (connectedComponentIn Z p) := by
  have hpre : IsPreconnected (ray '' Ici (0 : ℝ)) := by
    exact isPreconnected_Ici.image ray hcontinuous.continuousOn
  have hp : p ∈ ray '' Ici (0 : ℝ) := ⟨0, by simp, hzero⟩
  have hsubset : ray '' Ici (0 : ℝ) ⊆ connectedComponentIn Z p :=
    hpre.subset_connectedComponentIn hp (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hb
  have ht : 0 ≤ |r|+1 := by positivity
  have hbound := hr (hsubset ⟨|r|+1, ht, rfl⟩)
  have he := hescape (|r|+1) ht
  change dist (ray (|r|+1)) p ≤ r at hbound
  linarith [le_abs_self r]

omit [NormedSpace ℝ E] in
/-- Outside the two boundary sheets and the lens, a point is either beyond
the horizontal disk, below the lower sheet, or above the upper sheet. -/
theorem exterior_cases (g : GraphLens E) {p : E × ℝ}
    (hp : p ∉ g.lowerSheet ∪ g.upperSheet) (hout : p ∉ g.interior) :
    1 < ‖p.1‖ ∨ p.2 < g.lower p.1 ∨ g.upper p.1 < p.2 := by
  by_cases hx : ‖p.1‖ ≤ 1
  · right
    by_cases hl : p.2 < g.lower p.1
    · exact Or.inl hl
    · right
      by_contra hu
      have hlow : g.lower p.1 < p.2 := lt_of_le_of_ne (not_lt.mp hl) (by
        intro heq
        exact hp (Or.inl ⟨hx, heq.symm⟩))
      have hhigh : p.2 < g.upper p.1 := lt_of_le_of_ne (not_lt.mp hu) (by
        intro heq
        exact hp (Or.inr ⟨hx, heq⟩))
      have hxin : ‖p.1‖ < 1 := lt_of_le_of_ne hx (by
        intro heq
        have hboundary := g.boundary_eq p.1 heq
        linarith)
      exact hout ⟨hxin, hlow, hhigh⟩
  · exact Or.inl (not_le.mp hx)

omit [NormedSpace ℝ E] in
/-- Every exterior complementary component contains an unbounded vertical ray. -/
theorem not_isBounded_component_of_not_mem_interior (g : GraphLens E) {p : E × ℝ}
    (hp : p ∉ g.lowerSheet ∪ g.upperSheet) (hout : p ∉ g.interior) :
    ¬ Bornology.IsBounded (connectedComponentIn (g.lowerSheet ∪ g.upperSheet)ᶜ p) := by
  rcases g.exterior_cases hp hout with hx | hl | hu
  · apply not_isBounded_connectedComponentIn_of_ray (fun t ↦ (p.1, p.2+t))
      (by fun_prop) (by simp)
    · intro t _ hsheet
      rcases hsheet with hsheet | hsheet
      all_goals exact (not_le.mpr hx) hsheet.1
    · intro t ht
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg ht, max_eq_right ht, le_refl]
  · apply not_isBounded_connectedComponentIn_of_ray (fun t ↦ (p.1, p.2-t))
      (by fun_prop) (by simp)
    · intro t ht hsheet
      rcases hsheet with hsheet | hsheet
      · have heq : p.2-t = g.lower p.1 := hsheet.2
        linarith
      · have heq : p.2-t = g.upper p.1 := hsheet.2
        have horder := g.lower_le_upper_on_closedBall p.1 hsheet.1
        linarith
    · intro t ht
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left,
        abs_neg, abs_of_nonneg ht, max_eq_right ht, le_refl]
  · apply not_isBounded_connectedComponentIn_of_ray (fun t ↦ (p.1, p.2+t))
      (by fun_prop) (by simp)
    · intro t ht hsheet
      rcases hsheet with hsheet | hsheet
      · have heq : p.2+t = g.lower p.1 := hsheet.2
        have horder := g.lower_le_upper_on_closedBall p.1 hsheet.1
        linarith
      · have heq : p.2+t = g.upper p.1 := hsheet.2
        linarith
    · intro t ht
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg ht, max_eq_right ht, le_refl]

variable [ProperSpace E]

omit [NormedSpace ℝ E] in
theorem isCompact_closedLens (g : GraphLens E) : IsCompact g.closedLens := by
  rw [← g.image_lensParam_closed]
  exact ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc).image g.continuous_lensParam

omit [NormedSpace ℝ E] in
theorem isBounded_interior (g : GraphLens E) : Bornology.IsBounded g.interior :=
  g.isCompact_closedLens.isBounded.subset (by
    intro p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)

/-- The lens is exactly the complementary points with bounded component.
The explicit exclusion of sphere points avoids the empty-component convention. -/
theorem mem_interior_iff_bounded_component (g : GraphLens E) (p : E × ℝ) :
    p ∈ g.interior ↔ p ∉ Set.range (graphSphereMap g.lower g.upper) ∧
      Bornology.IsBounded (connectedComponentIn (Set.range (graphSphereMap g.lower g.upper))ᶜ p) := by
  rw [range_graphSphereMap g.boundary_eq]
  constructor
  · intro hp
    refine ⟨g.interior_subset_compl_sheets hp, ?_⟩
    change Bornology.IsBounded (connectedComponentIn (g.lowerSheet ∪ g.upperSheet)ᶜ p)
    rw [g.connectedComponentIn_compl_sheets p hp]
    exact g.isBounded_interior
  · rintro ⟨hp, hb⟩
    by_contra hout
    exact g.not_isBounded_component_of_not_mem_interior hp hout hb

theorem interior_eq_bounded_component_locus (g : GraphLens E) :
    g.interior = {p | p ∉ Set.range (graphSphereMap g.lower g.upper) ∧
      Bornology.IsBounded (connectedComponentIn (Set.range (graphSphereMap g.lower g.upper))ᶜ p)} := by
  ext p
  exact g.mem_interior_iff_bounded_component p

variable {F : Type*} [MetricSpace F] [ProperSpace F]

omit [NormedSpace ℝ E] in
/-- In proper metric spaces a homeomorphism preserves bounded sets, by
transporting their compact closures. No Lipschitz bound is needed. -/
theorem homeomorph_isBounded_image_iff (e : (E × ℝ) ≃ₜ F) (A : Set (E × ℝ)) :
    Bornology.IsBounded (e '' A) ↔ Bornology.IsBounded A := by
  constructor
  · intro hb
    apply (hb.isCompact_closure.image e.symm.continuous).isBounded.subset
    intro x hx
    exact ⟨e x, subset_closure ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  · intro hb
    exact (hb.isCompact_closure.image e.continuous).isBounded.subset
      (Set.image_mono subset_closure)

/-- The bounded-component characterization survives the actual physical
coordinate homeomorphism, including nonlinear variable-normal charts. -/
theorem image_interior_eq_bounded_component_locus (g : GraphLens E)
    (e : (E × ℝ) ≃ₜ F) :
    e '' g.interior = {p | p ∉ e '' Set.range (graphSphereMap g.lower g.upper) ∧
      Bornology.IsBounded (connectedComponentIn (e '' Set.range (graphSphereMap g.lower g.upper))ᶜ p)} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hcomp, hb⟩ := (g.mem_interior_iff_bounded_component x).mp hx
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hzx⟩
      exact hcomp (e.injective hzx ▸ hz)
    · have himage := e.image_connectedComponentIn
        (s := (Set.range (graphSphereMap g.lower g.upper))ᶜ) (x := x) hcomp
      rw [e.image_compl] at himage
      rw [← himage]
      exact (homeomorph_isBounded_image_iff e _).mpr hb
  · rintro ⟨hcomp, hb⟩
    have hpre : e.symm p ∉ Set.range (graphSphereMap g.lower g.upper) := by
      intro hx
      exact hcomp ⟨e.symm p, hx, e.apply_symm_apply p⟩
    have himage := e.image_connectedComponentIn
      (s := (Set.range (graphSphereMap g.lower g.upper))ᶜ) (x := e.symm p) hpre
    rw [e.image_compl, e.apply_symm_apply] at himage
    have hprebounded : Bornology.IsBounded
        (connectedComponentIn (Set.range (graphSphereMap g.lower g.upper))ᶜ (e.symm p)) := by
      apply (homeomorph_isBounded_image_iff e _).mp
      rwa [himage]
    exact ⟨e.symm p, (g.mem_interior_iff_bounded_component _).mpr ⟨hpre, hprebounded⟩,
      e.apply_symm_apply p⟩

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.not_isBounded_component_of_not_mem_interior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isCompact_closedLens,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.interior_eq_bounded_component_locus,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_interior_eq_bounded_component_locus] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
