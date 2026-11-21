import ExtendibilityPaper.Geometry.MicroRecipePointPushforward

/-!
# Isometric changes of horizontal coordinates

A horizontal linear isometry equivalence changes only the parameters of a
graph recipe. The physical lower and upper disks, enclosed interior and all
four configuration regions remain exactly the same. The normalized endpoint
deviations retain their half-Lipschitz bounds on the closed unit disk.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Change the horizontal coordinate and leave the vertical coordinate fixed. -/
def horizontalCoordinates (L : E' ≃ₗᵢ[ℝ] E) : (E' × ℝ) ≃ₜ (E × ℝ) :=
  L.toHomeomorph.prodCongr (Homeomorph.refl ℝ)

@[simp] theorem horizontalCoordinates_apply (L : E' ≃ₗᵢ[ℝ] E) (p : E' × ℝ) :
    horizontalCoordinates L p = (L p.1, p.2) := rfl

namespace GraphLens

def reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) : GraphLens E' where
  lower x := g.lower (L x)
  upper x := g.upper (L x)
  lower_lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using g.lower_lipschitz.dist_le_mul (L x) (L y)
  upper_lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using g.upper_lipschitz.dist_le_mul (L x) (L y)
  boundary_eq x hx := g.boundary_eq (L x) (by simpa using hx)
  interior_lt x hx := g.interior_lt (L x) (by simpa using hx)

@[simp] theorem reparametrize_lower (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) (x : E') :
    (g.reparametrize L).lower x = g.lower (L x) := rfl

@[simp] theorem reparametrize_upper (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) (x : E') :
    (g.reparametrize L).upper x = g.upper (L x) := rfl

@[simp] theorem mem_lowerSheet_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (p : E' × ℝ) : horizontalCoordinates L p ∈ g.lowerSheet ↔ p ∈ (g.reparametrize L).lowerSheet := by
  simp [lowerSheet]

@[simp] theorem mem_upperSheet_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (p : E' × ℝ) : horizontalCoordinates L p ∈ g.upperSheet ↔ p ∈ (g.reparametrize L).upperSheet := by
  simp [upperSheet]

@[simp] theorem mem_interior_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (p : E' × ℝ) : horizontalCoordinates L p ∈ g.interior ↔ p ∈ (g.reparametrize L).interior := by
  simp [interior]

@[simp] theorem mem_closedLens_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (p : E' × ℝ) : horizontalCoordinates L p ∈ g.closedLens ↔ p ∈ (g.reparametrize L).closedLens := by
  simp [closedLens]

@[simp] theorem image_lowerSheet_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) :
    horizontalCoordinates L '' (g.reparametrize L).lowerSheet = g.lowerSheet := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (g.mem_lowerSheet_reparametrize L x).mpr hx
  · intro hp
    obtain ⟨x, rfl⟩ := (horizontalCoordinates L).surjective p
    exact ⟨x, (g.mem_lowerSheet_reparametrize L x).mp hp, rfl⟩

@[simp] theorem image_upperSheet_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) :
    horizontalCoordinates L '' (g.reparametrize L).upperSheet = g.upperSheet := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (g.mem_upperSheet_reparametrize L x).mpr hx
  · intro hp
    obtain ⟨x, rfl⟩ := (horizontalCoordinates L).surjective p
    exact ⟨x, (g.mem_upperSheet_reparametrize L x).mp hp, rfl⟩

@[simp] theorem image_interior_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) :
    horizontalCoordinates L '' (g.reparametrize L).interior = g.interior := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (g.mem_interior_reparametrize L x).mpr hx
  · intro hp
    obtain ⟨x, rfl⟩ := (horizontalCoordinates L).surjective p
    exact ⟨x, (g.mem_interior_reparametrize L x).mp hp, rfl⟩

@[simp] theorem image_closedLens_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E) :
    horizontalCoordinates L '' (g.reparametrize L).closedLens = g.closedLens := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (g.mem_closedLens_reparametrize L x).mpr hx
  · intro hp
    obtain ⟨x, rfl⟩ := (horizontalCoordinates L).surjective p
    exact ⟨x, (g.mem_closedLens_reparametrize L x).mp hp, rfl⟩

omit [NormedSpace ℝ F] in
/-- Equality of the complete four-region physical partition. -/
theorem configurationOfMap_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (Φ : E × ℝ → F) (a : ℝ) :
    (g.reparametrize L).configurationOfMap (Φ ∘ horizontalCoordinates L) a =
      g.configurationOfMap Φ a := by
  simp only [configurationOfMap, Set.image_comp, image_lowerSheet_reparametrize,
    image_upperSheet_reparametrize, image_interior_reparametrize]

omit [NormedSpace ℝ F] in
theorem pushforwardConfiguration_reparametrize (g : GraphLens E) (L : E' ≃ₗᵢ[ℝ] E)
    (Φ : (E × ℝ) ≃ₜ F) (a : ℝ) :
    (g.reparametrize L).pushforwardConfiguration ((horizontalCoordinates L).trans Φ) a =
      g.pushforwardConfiguration Φ a := g.configurationOfMap_reparametrize L Φ a

end GraphLens

theorem normalizedSheetDeviation_reparametrize {r : ℝ} (L : E' ≃ₗᵢ[ℝ] E)
    (h : E → F) (v : E →ₗᵢ[ℝ] F)
    (hh : LipschitzOnWith (1 / 2) (normalizedSheetDeviation r h v)
      (Metric.closedBall (0 : E) 1)) :
    LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation r (h ∘ L) (v.comp L.toLinearIsometry))
      (Metric.closedBall (0 : E') 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : L x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx
  have hy' : L y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy
  simpa [normalizedSheetDeviation, Function.comp_def] using hh.dist_le_mul (L x) hx' (L y) hy'

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem image_unitDisk_comp_isometry (L : E' ≃ₗᵢ[ℝ] E) (h : E → F) :
    (h ∘ L) '' Metric.closedBall (0 : E') 1 = h '' Metric.closedBall (0 : E) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L x, by simpa using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L.symm x, by simpa using hx, by simp⟩

namespace StandardNearIdentityRecipe
variable {a R : ℝ}

/-- Reuse exactly the same physical recipe in any isometric horizontal space. -/
def reparametrize (q : StandardNearIdentityRecipe E F a R) (L : E' ≃ₗᵢ[ℝ] E) :
    StandardNearIdentityRecipe E' F a R where
  lens := q.lens.reparametrize L
  chart := (horizontalCoordinates L).trans q.chart
  horizontal := q.horizontal.comp L.toLinearIsometry
  localBase := q.localBase ∘ L
  localNormal := q.localNormal ∘ L
  agrees := by
    intro p hp
    exact q.agrees ((q.lens.mem_closedLens_reparametrize L p).mpr hp)
  equator := L.symm q.equator
  equator_norm := by simpa using q.equator_norm
  radius_pos := q.radius_pos
  thickness_pos := q.thickness_pos
  thickness_le := q.thickness_le
  lower_nearflat := normalizedSheetDeviation_reparametrize L
    (fun x => q.chart (x, q.lens.lower x)) q.horizontal q.lower_nearflat
  upper_nearflat := normalizedSheetDeviation_reparametrize L
    (fun x => q.chart (x, q.lens.upper x)) q.horizontal q.upper_nearflat

@[simp] theorem lowerSheet_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).lowerSheet = q.lowerSheet := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).lowerSheet = _
  rw [Set.image_comp, GraphLens.image_lowerSheet_reparametrize]
  rfl

@[simp] theorem upperSheet_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).upperSheet = q.upperSheet := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).upperSheet = _
  rw [Set.image_comp, GraphLens.image_upperSheet_reparametrize]
  rfl

@[simp] theorem interior_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).interior = q.interior := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).interior = _
  rw [Set.image_comp, GraphLens.image_interior_reparametrize]
  rfl

@[simp] theorem configuration_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).configuration = q.configuration :=
  q.lens.pushforwardConfiguration_reparametrize L q.chart a

@[simp] theorem referenceCenter_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).referenceCenter = q.referenceCenter := by
  simp [referenceCenter, reparametrize]

theorem lowerDiskImage_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (fun x => (q.reparametrize L).chart (x, (q.reparametrize L).lens.lower x)) ''
        Metric.closedBall (0 : E') 1 =
      (fun x => q.chart (x, q.lens.lower x)) '' Metric.closedBall (0 : E) 1 :=
  image_unitDisk_comp_isometry L (fun x => q.chart (x, q.lens.lower x))

theorem upperDiskImage_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (fun x => (q.reparametrize L).chart (x, (q.reparametrize L).lens.upper x)) ''
        Metric.closedBall (0 : E') 1 =
      (fun x => q.chart (x, q.lens.upper x)) '' Metric.closedBall (0 : E) 1 :=
  image_unitDisk_comp_isometry L (fun x => q.chart (x, q.lens.upper x))

@[simp] theorem range_sphereMap_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : Set.range (q.reparametrize L).sphereMap = Set.range q.sphereMap := by
  simp only [range_sphereMap, lowerSheet_reparametrize, upperSheet_reparametrize]

theorem image_lowerHemisphere_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (q.reparametrize L).sphereMap '' lowerHemisphere = q.sphereMap '' lowerHemisphere := by
  rw [image_lowerHemisphere, image_lowerHemisphere, lowerSheet_reparametrize]

theorem image_upperHemisphere_reparametrize (q : StandardNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (q.reparametrize L).sphereMap '' upperHemisphere = q.sphereMap '' upperHemisphere := by
  rw [image_upperHemisphere, image_upperHemisphere, upperSheet_reparametrize]

end StandardNearIdentityRecipe

theorem standardNearIdentityConfigurations_eq_of_isometry (L : E' ≃ₗᵢ[ℝ] E) (a R : ℝ) :
    standardNearIdentityConfigurations E' F a R = standardNearIdentityConfigurations E F a R := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.reparametrize L.symm, q.configuration_reparametrize L.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.reparametrize L, q.configuration_reparametrize L⟩

namespace StandardPointNearIdentityRecipe
variable [Subsingleton E] [Subsingleton E'] {a R : ℝ}

/-- The point-base case retains its actual endpoint gap under reparametrization. -/
def reparametrize (q : StandardPointNearIdentityRecipe E F a R) (L : E' ≃ₗᵢ[ℝ] E) :
    StandardPointNearIdentityRecipe E' F a R where
  lens := q.lens.reparametrize L
  chart := (horizontalCoordinates L).trans q.chart
  localBase := q.localBase ∘ L
  localNormal := q.localNormal ∘ L
  agrees := by
    intro p hp
    exact q.agrees ((q.lens.mem_closedLens_reparametrize L p).mpr hp)
  thickness_pos := q.thickness_pos
  gap_enclosed := by
    change dist (q.chart (L 0, q.lens.upper (L 0))) (q.chart (L 0, q.lens.lower (L 0))) + a ≤ R
    simpa using q.gap_enclosed

@[simp] theorem lowerSheet_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).lowerSheet = q.lowerSheet := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).lowerSheet = _
  rw [Set.image_comp, GraphLens.image_lowerSheet_reparametrize]
  rfl

@[simp] theorem upperSheet_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).upperSheet = q.upperSheet := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).upperSheet = _
  rw [Set.image_comp, GraphLens.image_upperSheet_reparametrize]
  rfl

@[simp] theorem interior_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).interior = q.interior := by
  change (q.chart ∘ horizontalCoordinates L) '' (q.lens.reparametrize L).interior = _
  rw [Set.image_comp, GraphLens.image_interior_reparametrize]
  rfl

@[simp] theorem configuration_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).configuration = q.configuration :=
  q.lens.pushforwardConfiguration_reparametrize L q.chart a

@[simp] theorem lowerEndpoint_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).lowerEndpoint = q.lowerEndpoint := by
  simp [lowerEndpoint, reparametrize]

@[simp] theorem upperEndpoint_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).upperEndpoint = q.upperEndpoint := by
  simp [upperEndpoint, reparametrize]

@[simp] theorem endpointGap_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : (q.reparametrize L).endpointGap = q.endpointGap := by
  simp only [endpointGap, lowerEndpoint_reparametrize, upperEndpoint_reparametrize]

@[simp] theorem range_sphereMap_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) : Set.range (q.reparametrize L).sphereMap = Set.range q.sphereMap := by
  simp only [range_sphereMap, lowerSheet_reparametrize, upperSheet_reparametrize]

theorem image_lowerHemisphere_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (q.reparametrize L).sphereMap '' lowerHemisphere = q.sphereMap '' lowerHemisphere := by
  rw [image_lowerHemisphere, image_lowerHemisphere, lowerSheet_reparametrize]

theorem image_upperHemisphere_reparametrize (q : StandardPointNearIdentityRecipe E F a R)
    (L : E' ≃ₗᵢ[ℝ] E) :
    (q.reparametrize L).sphereMap '' upperHemisphere = q.sphereMap '' upperHemisphere := by
  rw [image_upperHemisphere, image_upperHemisphere, upperSheet_reparametrize]

end StandardPointNearIdentityRecipe

theorem standardPointNearIdentityConfigurations_eq_of_isometry [Subsingleton E] [Subsingleton E']
    (L : E' ≃ₗᵢ[ℝ] E) (a R : ℝ) :
    standardPointNearIdentityConfigurations E' F a R = standardPointNearIdentityConfigurations E F a R := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.reparametrize L.symm, q.configuration_reparametrize L.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.reparametrize L, q.configuration_reparametrize L⟩

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.normalizedSheetDeviation_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.range_sphereMap_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.lowerDiskImage_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardNearIdentityConfigurations_eq_of_isometry,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_reparametrize,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardPointNearIdentityConfigurations_eq_of_isometry] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
