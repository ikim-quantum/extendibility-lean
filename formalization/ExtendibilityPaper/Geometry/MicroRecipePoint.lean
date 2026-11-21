import ExtendibilityPaper.Geometry.MicroRecipeStandard
import ExtendibilityPaper.Geometry.MicroRecipeInterior

/-!
# Microscopic graph recipes in physical dimension one

When the horizontal space is a point, the two graph disks are points and
there is no equator. Their separation is not controlled by the Lipschitz
constant. We therefore use the actual height gap to prove reference-ball
containment, without excluding dimension one from subsequent constructions.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace GraphLens

theorem physicalMap_vertical_dist (f : GraphFrame E F) (center : F)
    (r s t : ℝ) :
    dist (physicalMap f center r (0, s)) (physicalMap f center r (0, t)) =
      |r| * |s - t| := by
  simp only [physicalMap, dist_add_left, dist_smul₀, Real.norm_eq_abs,
    f.vertical_dist, Real.dist_eq]

variable [Subsingleton E]

/-- With a point horizontal space, each disk image is precisely one point. -/
theorem physicalLower_eq_singleton (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) :
    g.physicalLower f center r = {physicalMap f center r (0, g.lower 0)} := by
  ext y
  constructor
  · rintro ⟨⟨x,t⟩, ⟨_, ht⟩, rfl⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change t = g.lower 0 at ht
    subst t
    rfl
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ⟨(0, g.lower 0), ⟨by simp, rfl⟩, rfl⟩

theorem physicalUpper_eq_singleton (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) :
    g.physicalUpper f center r = {physicalMap f center r (0, g.upper 0)} := by
  ext y
  constructor
  · rintro ⟨⟨x,t⟩, ⟨_, ht⟩, rfl⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change t = g.upper 0 at ht
    subst t
    rfl
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ⟨(0, g.upper 0), ⟨by simp, rfl⟩, rfl⟩

omit [Subsingleton E] in
/-- The physical separation of the two endpoints is exactly their scaled gap. -/
theorem point_endpoint_dist (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 ≤ r) :
    dist (physicalMap f center r (0, g.upper 0))
      (physicalMap f center r (0, g.lower 0)) = r * (g.upper 0 - g.lower 0) := by
  rw [physicalMap_vertical_dist, abs_of_nonneg hr,
    abs_of_pos (sub_pos.mpr (g.interior_lt 0 (by simp)))]

theorem point_interior_dist_lt (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : 0 < r) {y : F}
    (hy : y ∈ g.physicalInterior f center r) :
    dist y (physicalMap f center r (0, g.lower 0)) < r * (g.upper 0 - g.lower 0) := by
  obtain ⟨⟨x,t⟩, hp, rfl⟩ := hy
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  change ‖(0 : E)‖ < 1 ∧ g.lower 0 < t ∧ t < g.upper 0 at hp
  rw [physicalMap_vertical_dist, abs_of_pos hr, abs_of_pos (sub_pos.mpr hp.2.1)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hp.2.2 _) hr

/-- Endpoint gap plus physical thickness controls the entire one-dimensional
microscopic recipe. No equator or universal gap bound is assumed. -/
theorem point_configuration_support_subset_ball (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a R : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hgap : r * (g.upper 0 - g.lower 0) + a ≤ R) :
    (g.configuration f center r a).support ⊆
      Metric.ball (physicalMap f center r (0, g.lower 0)) R := by
  have hgap_pos : 0 < r * (g.upper 0 - g.lower 0) :=
    mul_pos hr (sub_pos.mpr (g.interior_lt 0 (by simp)))
  rw [g.configuration_support, g.physicalLower_eq_singleton,
    g.physicalUpper_eq_singleton]
  intro y hy
  change dist y (physicalMap f center r (0, g.lower 0)) < R
  rcases hy with (hi | hl) | hu
  · have hd := g.point_interior_dist_lt f center r hr hi
    linarith
  · obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hl
    rw [Set.mem_singleton_iff] at hz
    subst z
    linarith
  · obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hu
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hd := dist_triangle y (physicalMap f center r (0, g.upper 0))
      (physicalMap f center r (0, g.lower 0))
    rw [g.point_endpoint_dist f center r hr.le] at hd
    linarith

end GraphLens

/-- A fixed-scale one-dimensional standard graph recipe with its actual
endpoint gap controlled. The gap condition is geometric input supplied by
the growth schedule; it does not follow from the vacuous disk Lipschitz bound. -/
structure StandardPointGraphRecipe (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) where
  lens : GraphLens E
  frame : GraphFrame E F
  translation : F
  radius_pos : 0 < R
  thickness_pos : 0 < a
  thickness_le : a ≤ R / 2
  gap_enclosed : R / 6 * (lens.upper 0 - lens.lower 0) + a ≤ R

namespace StandardPointGraphRecipe

variable [Subsingleton E] {a R : ℝ}

def scale (_q : StandardPointGraphRecipe E F a R) : ℝ := R / 6

theorem scale_pos (q : StandardPointGraphRecipe E F a R) : 0 < q.scale :=
  div_pos q.radius_pos (by norm_num)

def configuration (q : StandardPointGraphRecipe E F a R) : Configuration F :=
  q.lens.configuration q.frame q.translation q.scale a

def referenceCenter (q : StandardPointGraphRecipe E F a R) : F :=
  GraphLens.physicalMap q.frame q.translation q.scale (0, q.lens.lower 0)

theorem support_subset_ball (q : StandardPointGraphRecipe E F a R) :
    q.configuration.support ⊆ Metric.ball q.referenceCenter R :=
  q.lens.point_configuration_support_subset_ball q.frame q.translation q.scale a R
    q.scale_pos q.thickness_pos q.gap_enclosed

def sphereMap (q : StandardPointGraphRecipe E F a R) : UnitSphere E → F :=
  q.lens.physicalSphereMap q.frame q.translation q.scale

theorem isEmbedding_sphereMap [ProperSpace E] (q : StandardPointGraphRecipe E F a R) :
    Topology.IsEmbedding q.sphereMap :=
  q.lens.isEmbedding_physicalSphereMap q.frame q.translation q.scale q.scale_pos.ne'

theorem normalized_lower_lipschitz (q : StandardPointGraphRecipe E F a R) :
    LipschitzWith (1 / 2) (fun x => q.scale⁻¹ •
      GraphLens.physicalMap q.frame q.translation q.scale (x, q.lens.lower x) -
        q.frame.horizontalLinearIsometry x) :=
  GraphLens.normalizedPhysicalSheet_lipschitz q.frame q.translation q.scale q.scale_pos.ne'
    q.lens.lower q.lens.lower_lipschitz

theorem normalized_upper_lipschitz (q : StandardPointGraphRecipe E F a R) :
    LipschitzWith (1 / 2) (fun x => q.scale⁻¹ •
      GraphLens.physicalMap q.frame q.translation q.scale (x, q.lens.upper x) -
        q.frame.horizontalLinearIsometry x) :=
  GraphLens.normalizedPhysicalSheet_lipschitz q.frame q.translation q.scale q.scale_pos.ne'
    q.lens.upper q.lens.upper_lipschitz

end StandardPointGraphRecipe

/-- The controlled-gap standard graph family for a point horizontal space. -/
def standardPointGraphConfigurations (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a R : ℝ) : Set (Configuration F) :=
  Set.range (fun q : StandardPointGraphRecipe E F a R => q.configuration)

theorem standardPointGraphConfigurations_support_bounded [Subsingleton E]
    {a R : ℝ} {p : Configuration F} (hp : p ∈ standardPointGraphConfigurations E F a R) :
    ∃ c : F, p.support ⊆ Metric.ball c R := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.referenceCenter, q.support_subset_ball⟩

end ExtendibilityPaper.Geometry.MicroRecipe
