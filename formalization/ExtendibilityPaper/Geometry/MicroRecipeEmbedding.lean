import ExtendibilityPaper.Geometry.MicroRecipe
import ExtendibilityPaper.Geometry.MicroRecipeSphere
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Physical embedded spheres and their two graph disks

A nonzero physical dilation and a genuine coordinate chart transport the
explicit graph-sphere embedding into the ambient space. The two disk images
are exactly the lower and upper sets used by a microscopic recipe. These
results do not assume or claim a Jordan or linking-number characterization.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The physical coordinate map is an affine homeomorphism at nonzero scale. -/
def physicalHomeomorph (f : GraphFrame E F) (center : F) (r : ℝ) (hr : r ≠ 0) :
    (E × ℝ) ≃ₜ F where
  toFun := physicalMap f center r
  invFun y := f.chart.symm (r⁻¹ • (y - center))
  left_inv p := by simp [physicalMap, hr]
  right_inv y := by simp [physicalMap, hr]
  continuous_toFun := continuous_const.add (f.chart.continuous.const_smul r)
  continuous_invFun := f.chart.symm.continuous.comp
    ((continuous_id.sub continuous_const).const_smul r⁻¹)

@[simp] theorem physicalHomeomorph_apply (f : GraphFrame E F) (center : F)
    (r : ℝ) (hr : r ≠ 0) (p : E × ℝ) :
    physicalHomeomorph f center r hr p = physicalMap f center r p := rfl

theorem continuous_physicalMap (f : GraphFrame E F) (center : F) (r : ℝ) :
    Continuous (physicalMap f center r) :=
  continuous_const.add (f.chart.continuous.const_smul r)

theorem injective_physicalMap (f : GraphFrame E F) (center : F) (r : ℝ) (hr : r ≠ 0) :
    Function.Injective (physicalMap f center r) :=
  (physicalHomeomorph f center r hr).injective

theorem isEmbedding_physicalMap (f : GraphFrame E F) (center : F) (r : ℝ) (hr : r ≠ 0) :
    Topology.IsEmbedding (physicalMap f center r) :=
  (physicalHomeomorph f center r hr).isEmbedding

/-- The actual sphere parametrization in the physical ambient space. -/
def physicalSphereMap (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ) :
    UnitSphere E → F :=
  physicalMap f center r ∘ graphSphereMap g.lower g.upper

theorem continuous_physicalSphereMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) : Continuous (g.physicalSphereMap f center r) :=
  (continuous_physicalMap f center r).comp
    (continuous_graphSphereMap g.lower_lipschitz.continuous
      g.upper_lipschitz.continuous g.boundary_eq)

theorem injective_physicalSphereMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    Function.Injective (g.physicalSphereMap f center r) :=
  (injective_physicalMap f center r hr).comp (injective_graphSphereMap g.interior_lt)

theorem isEmbedding_physicalSphereMap [ProperSpace E]
    (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ) (hr : r ≠ 0) :
    Topology.IsEmbedding (g.physicalSphereMap f center r) :=
  (isEmbedding_physicalMap f center r hr).comp
    (isEmbedding_graphSphereMap g.lower_lipschitz.continuous
      g.upper_lipschitz.continuous g.boundary_eq g.interior_lt)

theorem image_physicalSphereMap_lowerHemisphere (g : GraphLens E)
    (f : GraphFrame E F) (center : F) (r : ℝ) :
    g.physicalSphereMap f center r '' lowerHemisphere = g.physicalLower f center r := by
  rw [physicalSphereMap, Set.image_comp, image_lowerHemisphere]
  rfl

theorem image_physicalSphereMap_upperHemisphere (g : GraphLens E)
    (f : GraphFrame E F) (center : F) (r : ℝ) :
    g.physicalSphereMap f center r '' upperHemisphere = g.physicalUpper f center r := by
  rw [physicalSphereMap, Set.image_comp, image_upperHemisphere g.boundary_eq]
  rfl

theorem range_physicalSphereMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) :
    Set.range (g.physicalSphereMap f center r) =
      g.physicalLower f center r ∪ g.physicalUpper f center r := by
  rw [physicalSphereMap, Set.range_comp, range_graphSphereMap g.boundary_eq,
    Set.image_union]
  rfl

/-- The lower graph disk parametrized by the closed unit ball. -/
def lowerDiskMap (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ)
    (x : Metric.closedBall (0 : E) 1) : F :=
  physicalMap f center r (x.val, g.lower x.val)

/-- The upper graph disk parametrized by the closed unit ball. -/
def upperDiskMap (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ)
    (x : Metric.closedBall (0 : E) 1) : F :=
  physicalMap f center r (x.val, g.upper x.val)

theorem continuous_lowerDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) : Continuous (g.lowerDiskMap f center r) :=
  (continuous_physicalMap f center r).comp
    (continuous_subtype_val.prodMk
      (g.lower_lipschitz.continuous.comp continuous_subtype_val))

theorem continuous_upperDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) : Continuous (g.upperDiskMap f center r) :=
  (continuous_physicalMap f center r).comp
    (continuous_subtype_val.prodMk
      (g.upper_lipschitz.continuous.comp continuous_subtype_val))

theorem isEmbedding_lowerDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    Topology.IsEmbedding (g.lowerDiskMap f center r) :=
  (isEmbedding_physicalMap f center r hr).comp
    ((isEmbedding_graph g.lower_lipschitz.continuous).comp Topology.IsEmbedding.subtypeVal)

theorem isEmbedding_upperDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    Topology.IsEmbedding (g.upperDiskMap f center r) :=
  (isEmbedding_physicalMap f center r hr).comp
    ((isEmbedding_graph g.upper_lipschitz.continuous).comp Topology.IsEmbedding.subtypeVal)

theorem range_lowerDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) :
    Set.range (g.lowerDiskMap f center r) = g.physicalLower f center r := by
  change Set.range (physicalMap f center r ∘
    ((fun x : E => (x, g.lower x)) ∘ Subtype.val)) = _
  rw [Set.range_comp, Set.range_comp, Subtype.range_coe_subtype]
  change physicalMap f center r ''
    ((fun x : E => (x, g.lower x)) '' Metric.closedBall (0 : E) 1) = _
  rw [← graphSheetClosedBall_eq_image]
  rfl

theorem range_upperDiskMap (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) :
    Set.range (g.upperDiskMap f center r) = g.physicalUpper f center r := by
  change Set.range (physicalMap f center r ∘
    ((fun x : E => (x, g.upper x)) ∘ Subtype.val)) = _
  rw [Set.range_comp, Set.range_comp, Subtype.range_coe_subtype]
  change physicalMap f center r ''
    ((fun x : E => (x, g.upper x)) '' Metric.closedBall (0 : E) 1) = _
  rw [← graphSheetClosedBall_eq_image]
  rfl

/-- The two disk parametrizations agree on exactly their common sphere boundary. -/
theorem lowerDiskMap_eq_upperDiskMap_iff (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) (x y : Metric.closedBall (0 : E) 1) :
    g.lowerDiskMap f center r x = g.upperDiskMap f center r y ↔
      x = y ∧ ‖x.val‖ = 1 := by
  constructor
  · intro he
    have hpair := injective_physicalMap f center r hr he
    have hxy : x = y := Subtype.ext (congrArg Prod.fst hpair)
    subst y
    refine ⟨rfl, ?_⟩
    have hheight := congrArg Prod.snd hpair
    have hx : ‖x.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    by_contra hne
    exact (ne_of_lt (g.interior_lt x.val (lt_of_le_of_ne hx hne))) hheight
  · rintro ⟨rfl, hx⟩
    unfold lowerDiskMap upperDiskMap
    rw [g.boundary_eq x.val hx]

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
