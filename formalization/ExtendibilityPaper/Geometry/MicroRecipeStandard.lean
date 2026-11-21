import ExtendibilityPaper.Geometry.MicroRecipeEmbedding
import ExtendibilityPaper.Geometry.MicroRecipeBounds

/-!
# A fixed-scale family of standard graph recipes

These recipes form a concrete graph subclass of the manuscript's standard
microscopic configurations. The physical graph scale is exactly `R / 6` and
the thickness satisfies `0 < a ≤ R / 2`. The interior is the graph lens itself,
and every physical region is obtained from the literal two-sheet construction.

This module does not assert equivalence with the full family defined using
arbitrary spheres and linking degree. The explicit unit equator point also
records the dimension requirement needed for the radius estimate.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The common horizontal comparison map is an actual linear isometry. -/
def GraphFrame.horizontalLinearIsometry (f : GraphFrame E F) : E →ₗᵢ[ℝ] F where
  toFun x := f.chart (x, 0)
  map_add' x y := by simpa using f.chart.map_add (x, 0) (y, 0)
  map_smul' t x := by simpa using f.chart.map_smul t (x, 0)
  norm_map' x := f.horizontal_norm x

@[simp] theorem GraphFrame.horizontalLinearIsometry_apply (f : GraphFrame E F) (x : E) :
    f.horizontalLinearIsometry x = f.chart (x, 0) := rfl

/-- Actual geometric data for a standard microscopic graph configuration. -/
structure StandardGraphRecipe (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) where
  lens : GraphLens E
  frame : GraphFrame E F
  translation : F
  equator : E
  equator_norm : ‖equator‖ = 1
  radius_pos : 0 < R
  thickness_pos : 0 < a
  thickness_le : a ≤ R / 2

namespace StandardGraphRecipe

variable {a R : ℝ}

/-- The graph scale is fixed exactly, rather than supplied independently. -/
def scale (_q : StandardGraphRecipe E F a R) : ℝ := R / 6

theorem scale_pos (q : StandardGraphRecipe E F a R) : 0 < q.scale := by
  dsimp [scale]
  linarith [q.radius_pos]

theorem thickness_le_three_scale (q : StandardGraphRecipe E F a R) : a ≤ 3 * q.scale := by
  dsimp [scale]
  linarith [q.thickness_le]

/-- The two actual physical graph disks and their actual enclosed lens. -/
def lowerSheet (q : StandardGraphRecipe E F a R) : Set F :=
  q.lens.physicalLower q.frame q.translation q.scale

def upperSheet (q : StandardGraphRecipe E F a R) : Set F :=
  q.lens.physicalUpper q.frame q.translation q.scale

def interior (q : StandardGraphRecipe E F a R) : Set F :=
  q.lens.physicalInterior q.frame q.translation q.scale

/-- The literal BCDE partition of the two thickened graph disks. -/
def configuration (q : StandardGraphRecipe E F a R) : Configuration F :=
  q.lens.configuration q.frame q.translation q.scale a

/-- A concrete common boundary point centers the radius-`R` bound. -/
def referenceCenter (q : StandardGraphRecipe E F a R) : F :=
  GraphLens.physicalMap q.frame q.translation q.scale (q.equator, q.lens.lower q.equator)

theorem configuration_B (q : StandardGraphRecipe E F a R) :
    q.configuration.B = Metric.thickening a q.lowerSheet \ Metric.thickening a q.upperSheet := rfl

theorem configuration_C (q : StandardGraphRecipe E F a R) :
    q.configuration.C = q.interior \
      (Metric.thickening a q.lowerSheet ∪ Metric.thickening a q.upperSheet) := rfl

theorem configuration_D (q : StandardGraphRecipe E F a R) :
    q.configuration.D = Metric.thickening a q.upperSheet \ Metric.thickening a q.lowerSheet := rfl

theorem configuration_E (q : StandardGraphRecipe E F a R) :
    q.configuration.E = Metric.thickening a q.lowerSheet ∩ Metric.thickening a q.upperSheet := rfl

@[simp] theorem configuration_input (q : StandardGraphRecipe E F a R) :
    q.configuration.input = Metric.thickening a q.lowerSheet :=
  q.lens.configuration_input q.frame q.translation q.scale a

@[simp] theorem configuration_discardedSide (q : StandardGraphRecipe E F a R) :
    q.configuration.discardedSide = Metric.thickening a q.upperSheet :=
  q.lens.configuration_discardedSide q.frame q.translation q.scale a

theorem referenceCenter_mem_sheets (q : StandardGraphRecipe E F a R) :
    q.referenceCenter ∈ q.lowerSheet ∩ q.upperSheet :=
  q.lens.boundary_point_mem_physicalSheets q.frame q.translation q.scale
    q.equator q.equator_norm

theorem referenceCenter_mem_E (q : StandardGraphRecipe E F a R) :
    q.referenceCenter ∈ q.configuration.E := by
  rw [q.configuration_E]
  constructor
  · exact Metric.mem_thickening_iff.mpr
      ⟨q.referenceCenter, q.referenceCenter_mem_sheets.1, by simpa using q.thickness_pos⟩
  · exact Metric.mem_thickening_iff.mpr
      ⟨q.referenceCenter, q.referenceCenter_mem_sheets.2, by simpa using q.thickness_pos⟩

/-- The whole microscopic gate support lies in an actual open ball of radius `R`. -/
theorem support_subset_ball (q : StandardGraphRecipe E F a R) :
    q.configuration.support ⊆ Metric.ball q.referenceCenter R :=
  q.lens.configuration_support_subset_ball_of_scale_le q.frame q.translation
    q.scale a R q.scale_pos q.thickness_le_three_scale le_rfl q.equator q.equator_norm

/-- The physical parametrization of the glued sphere. -/
def sphereMap (q : StandardGraphRecipe E F a R) : UnitSphere E → F :=
  q.lens.physicalSphereMap q.frame q.translation q.scale

theorem isEmbedding_sphereMap [ProperSpace E] (q : StandardGraphRecipe E F a R) :
    Topology.IsEmbedding q.sphereMap :=
  q.lens.isEmbedding_physicalSphereMap q.frame q.translation q.scale q.scale_pos.ne'

theorem image_lowerHemisphere (q : StandardGraphRecipe E F a R) :
    q.sphereMap '' lowerHemisphere = q.lowerSheet :=
  q.lens.image_physicalSphereMap_lowerHemisphere q.frame q.translation q.scale

theorem image_upperHemisphere (q : StandardGraphRecipe E F a R) :
    q.sphereMap '' upperHemisphere = q.upperSheet :=
  q.lens.image_physicalSphereMap_upperHemisphere q.frame q.translation q.scale

theorem range_sphereMap (q : StandardGraphRecipe E F a R) :
    Set.range q.sphereMap = q.lowerSheet ∪ q.upperSheet :=
  q.lens.range_physicalSphereMap q.frame q.translation q.scale

/-- The literal lower and upper graph maps, before restricting to the unit disk. -/
def lowerMap (q : StandardGraphRecipe E F a R) (x : E) : F :=
  GraphLens.physicalMap q.frame q.translation q.scale (x, q.lens.lower x)

def upperMap (q : StandardGraphRecipe E F a R) (x : E) : F :=
  GraphLens.physicalMap q.frame q.translation q.scale (x, q.lens.upper x)

def lowerDiskMap (q : StandardGraphRecipe E F a R) : Metric.closedBall (0 : E) 1 → F :=
  q.lens.lowerDiskMap q.frame q.translation q.scale

def upperDiskMap (q : StandardGraphRecipe E F a R) : Metric.closedBall (0 : E) 1 → F :=
  q.lens.upperDiskMap q.frame q.translation q.scale

theorem isEmbedding_lowerDiskMap (q : StandardGraphRecipe E F a R) :
    Topology.IsEmbedding q.lowerDiskMap :=
  q.lens.isEmbedding_lowerDiskMap q.frame q.translation q.scale q.scale_pos.ne'

theorem isEmbedding_upperDiskMap (q : StandardGraphRecipe E F a R) :
    Topology.IsEmbedding q.upperDiskMap :=
  q.lens.isEmbedding_upperDiskMap q.frame q.translation q.scale q.scale_pos.ne'

theorem range_lowerDiskMap (q : StandardGraphRecipe E F a R) :
    Set.range q.lowerDiskMap = q.lowerSheet :=
  q.lens.range_lowerDiskMap q.frame q.translation q.scale

theorem range_upperDiskMap (q : StandardGraphRecipe E F a R) :
    Set.range q.upperDiskMap = q.upperSheet :=
  q.lens.range_upperDiskMap q.frame q.translation q.scale

/-- The normalized lower sheet is half-Lipschitz from the common linear isometry. -/
theorem normalized_lower_lipschitz (q : StandardGraphRecipe E F a R) :
    LipschitzWith (1 / 2)
      (fun x => q.scale⁻¹ • q.lowerMap x - q.frame.horizontalLinearIsometry x) :=
  GraphLens.normalizedPhysicalSheet_lipschitz q.frame q.translation q.scale q.scale_pos.ne'
    q.lens.lower q.lens.lower_lipschitz

/-- The normalized upper sheet uses exactly the same comparison isometry. -/
theorem normalized_upper_lipschitz (q : StandardGraphRecipe E F a R) :
    LipschitzWith (1 / 2)
      (fun x => q.scale⁻¹ • q.upperMap x - q.frame.horizontalLinearIsometry x) :=
  GraphLens.normalizedPhysicalSheet_lipschitz q.frame q.translation q.scale q.scale_pos.ne'
    q.lens.upper q.lens.upper_lipschitz

end StandardGraphRecipe

/-- The fixed-scale graph subclass of standard microscopic configurations. -/
def standardGraphConfigurations (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) : Set (Configuration F) :=
  Set.range (fun q : StandardGraphRecipe E F a R => q.configuration)

/-- Every member of this concrete family has support in a radius-`R` physical ball. -/
theorem standardGraphConfigurations_support_bounded {a R : ℝ} {p : Configuration F}
    (hp : p ∈ standardGraphConfigurations E F a R) :
    ∃ c : F, p.support ⊆ Metric.ball c R := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.referenceCenter, q.support_subset_ball⟩

end ExtendibilityPaper.Geometry.MicroRecipe
