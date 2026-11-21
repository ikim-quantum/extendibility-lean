import ExtendibilityPaper.Geometry.MicroRecipeInterior
import ExtendibilityPaper.Geometry.MicroRecipePhysicalGate

/-!
# Graph recipes in genuine nonlinear physical coordinates

A global homeomorphism transports the two graph sheets and their explicitly
enclosed lens to the ambient space. All neighborhoods use the ambient metric.
The lens is proved to be the full complementary component of the transported
sphere. Agreement on the closed lens identifies these recipes with images
under an actual local chart, without choosing a new interior independently.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The literal four-region partition formed from images of both sheets and
the height-defined lens, with neighborhoods in the actual target metric. -/
def configurationOfMap (g : GraphLens E) (Φ : E × ℝ → F) (a : ℝ) : Configuration F := by
  let L := Metric.thickening a (Φ '' g.lowerSheet)
  let U := Metric.thickening a (Φ '' g.upperSheet)
  refine ⟨L \ U, (Φ '' g.interior) \ (L ∪ U), U \ L, L ∩ U,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Set.disjoint_left.mpr <;> intro x hx hy <;> simp_all

/-- The actual graph configuration transported by a global homeomorphism. -/
def pushforwardConfiguration (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) (a : ℝ) :
    Configuration F := g.configurationOfMap e a

@[simp] theorem configurationOfMap_input (g : GraphLens E) (Φ : E × ℝ → F) (a : ℝ) :
    (g.configurationOfMap Φ a).input = Metric.thickening a (Φ '' g.lowerSheet) := by
  ext x
  simp only [Configuration.input, configurationOfMap, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

@[simp] theorem configurationOfMap_discardedSide (g : GraphLens E) (Φ : E × ℝ → F) (a : ℝ) :
    (g.configurationOfMap Φ a).discardedSide = Metric.thickening a (Φ '' g.upperSheet) := by
  ext x
  simp only [Configuration.discardedSide, configurationOfMap, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

theorem configurationOfMap_support (g : GraphLens E) (Φ : E × ℝ → F) (a : ℝ) :
    (g.configurationOfMap Φ a).support = Φ '' g.interior ∪
      Metric.thickening a (Φ '' g.lowerSheet) ∪ Metric.thickening a (Φ '' g.upperSheet) := by
  ext x
  simp only [Configuration.support, configurationOfMap, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

/-- The previous affine recipe is the corresponding special case. -/
theorem configurationOfMap_physicalMap [NormedSpace ℝ E] [NormedSpace ℝ F] (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) :
    g.configurationOfMap (physicalMap f center r) a = g.configuration f center r a := rfl

/-- The actual parametrization of the transported graph sphere. -/
def pushforwardSphereMap (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) : UnitSphere E → F :=
  e ∘ graphSphereMap g.lower g.upper

theorem isEmbedding_pushforwardSphereMap [ProperSpace E]
    (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) : Topology.IsEmbedding (g.pushforwardSphereMap e) :=
  e.isEmbedding.comp
    (isEmbedding_graphSphereMap g.lower_lipschitz.continuous
      g.upper_lipschitz.continuous g.boundary_eq g.interior_lt)

theorem image_pushforwardSphereMap_lowerHemisphere (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    g.pushforwardSphereMap e '' lowerHemisphere = e '' g.lowerSheet := by
  rw [pushforwardSphereMap, Set.image_comp, image_lowerHemisphere]
  rfl

theorem image_pushforwardSphereMap_upperHemisphere (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    g.pushforwardSphereMap e '' upperHemisphere = e '' g.upperSheet := by
  rw [pushforwardSphereMap, Set.image_comp, image_upperHemisphere g.boundary_eq]
  rfl

theorem range_pushforwardSphereMap (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    Set.range (g.pushforwardSphereMap e) = e '' g.lowerSheet ∪ e '' g.upperSheet := by
  rw [pushforwardSphereMap, Set.range_comp, range_graphSphereMap g.boundary_eq,
    Set.image_union]
  rfl

theorem isOpen_pushforwardInterior (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    IsOpen (e '' g.interior) := e.isOpenMap _ g.isOpen_interior

theorem isPathConnected_pushforwardInterior [NormedSpace ℝ E] (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    IsPathConnected (e '' g.interior) := g.isPathConnected_interior.image e.continuous

theorem closure_pushforwardInterior [NormedSpace ℝ E] (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    closure (e '' g.interior) = e '' g.closedLens := by
  rw [← Homeomorph.image_closure, g.closure_interior]

theorem frontier_pushforwardInterior [NormedSpace ℝ E] (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) :
    frontier (e '' g.interior) = e '' g.lowerSheet ∪ e '' g.upperSheet := by
  rw [← Homeomorph.image_frontier, g.frontier_interior, Set.image_union]

/-- The transported lens is the full connected component of the sphere
complement containing any transported interior point. -/
theorem connectedComponentIn_compl_pushforwardSphere [NormedSpace ℝ E] (g : GraphLens E)
    (e : (E × ℝ) ≃ₜ F) (p : E × ℝ) (hp : p ∈ g.interior) :
    connectedComponentIn (Set.range (g.pushforwardSphereMap e))ᶜ (e p) =
      e '' g.interior := by
  have hm := e.image_connectedComponentIn (g.interior_subset_compl_sheets hp)
  rw [g.connectedComponentIn_compl_sheets p hp, e.image_compl, Set.image_union] at hm
  rw [g.range_pushforwardSphereMap]
  exact hm.symm

theorem pushforwardInterior_eq_component_of_midpoint [NormedSpace ℝ E] (g : GraphLens E)
    (e : (E × ℝ) ≃ₜ F) :
    e '' g.interior = connectedComponentIn (Set.range (g.pushforwardSphereMap e))ᶜ
      (e ((0 : E), (g.lower 0 + g.upper 0) / 2)) :=
  (g.connectedComponentIn_compl_pushforwardSphere e _ g.midpoint_mem_interior).symm

omit [NormedAddCommGroup F] in
private theorem gate_ext {g h : Gate F}
    (hs : g.support = h.support) (hi : g.input = h.input) (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

theorem configurationOfMap_toGate_eq_replacement (g : GraphLens E) (Φ : E × ℝ → F) (a : ℝ) :
    (g.configurationOfMap Φ a).toGate = Gate.replacement (Φ '' g.interior)
      (Metric.thickening a (Φ '' g.lowerSheet)) (Metric.thickening a (Φ '' g.upperSheet)) := by
  apply gate_ext
  · exact g.configurationOfMap_support Φ a
  · exact g.configurationOfMap_input Φ a
  · change (g.configurationOfMap Φ a).output = _
    rw [Configuration.output_eq_support_sdiff_discardedSide,
      configurationOfMap_support, configurationOfMap_discardedSide]
    rfl

/-- Positive physical thickness absorbs the upper face of the graph band,
giving the exact replacement gate in the actual target metric. -/
theorem configurationOfMap_toGate_eq_graphBand (g : GraphLens E) (Φ : E × ℝ → F)
    {a : ℝ} (ha : 0 < a) :
    (g.configurationOfMap Φ a).toGate = Gate.replacement
      (Φ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper)
      (Metric.thickening a (Φ '' g.lowerSheet)) (Metric.thickening a (Φ '' g.upperSheet)) := by
  have hI : Φ '' g.interior ⊆
      Φ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper :=
    Set.image_mono g.interior_subset_graphBand
  have hB : Φ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ⊆
      Φ '' g.interior ∪ Metric.thickening a (Φ '' g.upperSheet) := by
    rintro x ⟨p, hp, rfl⟩
    rcases g.graphBand_subset_interior_union_upperSheet hp with hp | hp
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr (Metric.mem_thickening_iff.mpr ⟨Φ p, ⟨p, hp, rfl⟩, by simpa using ha⟩)
  rw [configurationOfMap_toGate_eq_replacement]
  have hs : (Φ '' g.interior ∪ Metric.thickening a (Φ '' g.lowerSheet)) ∪
      Metric.thickening a (Φ '' g.upperSheet) =
      (Φ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ∪
      Metric.thickening a (Φ '' g.lowerSheet)) ∪ Metric.thickening a (Φ '' g.upperSheet) := by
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
  · exact congrArg (fun S => S \ Metric.thickening a (Φ '' g.upperSheet)) hs

theorem pushforwardConfiguration_toGate_eq_graphBand (g : GraphLens E)
    (e : (E × ℝ) ≃ₜ F) {a : ℝ} (ha : 0 < a) :
    (g.pushforwardConfiguration e a).toGate = Gate.replacement
      (e '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper)
      (Metric.thickening a (e '' g.lowerSheet)) (Metric.thickening a (e '' g.upperSheet)) :=
  g.configurationOfMap_toGate_eq_graphBand e ha

/-- Inverse metric control gives actual buffered gate transformations for a
nonlinear homeomorphism, as it does for an affine normal frame. -/
theorem pushforwardConfiguration_transforms (g : GraphLens E) (e : (E × ℝ) ≃ₜ F)
    {a : ℝ} (ha : 0 < a) {K : ℝ≥0} (hK : 0 < K) (he : LipschitzWith K e.symm)
    (hoff : ∀ x, 1 < ‖x‖ → g.lower x = g.upper x) :
    (g.pushforwardConfiguration e a).toGate.Transforms
      (e '' TameGrowth.subgraph (fun x => g.lower x + 2 * (K : ℝ) * a))
      (e '' TameGrowth.subgraph (fun x => g.upper x - 2 * (K : ℝ) * a)) := by
  rw [g.pushforwardConfiguration_toGate_eq_graphBand e ha]
  have hoff' : ∀ x ∉ Metric.closedBall (0 : E) 1, g.lower x = g.upper x := by
    intro x hx
    exact hoff x (by simpa using hx)
  have h := physical_graphBand_gate_transforms e ha.le
    (g.lower_lipschitz.weaken (by norm_num))
    (g.upper_lipschitz.weaken (by norm_num)) hoff' he hK
  have hl : TameGrowth.graphSheet (Metric.closedBall (0 : E) 1) g.lower = g.lowerSheet := by
    ext p
    simp [TameGrowth.graphSheet, lowerSheet]
  have hu : TameGrowth.graphSheet (Metric.closedBall (0 : E) 1) g.upper = g.upperSheet := by
    ext p
    simp [TameGrowth.graphSheet, upperSheet]
  rwa [hl, hu] at h

theorem lowerSheet_subset_closedLens (g : GraphLens E) : g.lowerSheet ⊆ g.closedLens := by
  rintro p ⟨hp, ht⟩
  exact ⟨hp, ht.ge, ht.le.trans (g.lower_le_upper_on_closedBall p.1 hp)⟩

theorem upperSheet_subset_closedLens (g : GraphLens E) : g.upperSheet ⊆ g.closedLens := by
  rintro p ⟨hp, ht⟩
  exact ⟨hp, (g.lower_le_upper_on_closedBall p.1 hp).trans ht.ge, ht.le⟩

theorem interior_subset_closedLens (g : GraphLens E) : g.interior ⊆ g.closedLens :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem graphBand_subset_closedLens (g : GraphLens E) :
    TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper ⊆ g.closedLens :=
  fun _ hp => ⟨by simpa using hp.1, hp.2.1.le, hp.2.2⟩

omit [NormedAddCommGroup F] in
/-- Agreement with a local chart on the closed lens identifies both physical
sheet images, the interior image, and the graph-band image exactly. -/
theorem images_eq_of_eqOn_closedLens (g : GraphLens E) (Φ Ψ : E × ℝ → F)
    (h : Set.EqOn Φ Ψ g.closedLens) :
    Φ '' g.lowerSheet = Ψ '' g.lowerSheet ∧
      Φ '' g.upperSheet = Ψ '' g.upperSheet ∧
      Φ '' g.interior = Ψ '' g.interior ∧
      Φ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper =
        Ψ '' TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper := by
  exact ⟨Set.image_congr (fun p hp => h (g.lowerSheet_subset_closedLens hp)),
    Set.image_congr (fun p hp => h (g.upperSheet_subset_closedLens hp)),
    Set.image_congr (fun p hp => h (g.interior_subset_closedLens hp)),
    Set.image_congr (fun p hp => h (g.graphBand_subset_closedLens hp))⟩

theorem configurationOfMap_eq_of_eqOn_closedLens (g : GraphLens E) (Φ Ψ : E × ℝ → F)
    (h : Set.EqOn Φ Ψ g.closedLens) (a : ℝ) :
    g.configurationOfMap Φ a = g.configurationOfMap Ψ a := by
  obtain ⟨hL, hU, hI, _⟩ := g.images_eq_of_eqOn_closedLens Φ Ψ h
  unfold configurationOfMap
  simp only [hL, hU, hI]

/-- A global extension of the actual local chart produces exactly that
chart's literal metric recipe; its behavior elsewhere does not alter the gate. -/
theorem pushforwardConfiguration_eq_local (g : GraphLens E) (e : (E × ℝ) ≃ₜ F)
    (Φ : E × ℝ → F) (h : Set.EqOn e Φ g.closedLens) (a : ℝ) :
    g.pushforwardConfiguration e a = g.configurationOfMap Φ a :=
  g.configurationOfMap_eq_of_eqOn_closedLens e Φ h a

/-- The transported sphere is pointwise the actual local-chart sphere. -/
theorem pushforwardSphereMap_eq_local (g : GraphLens E) (e : (E × ℝ) ≃ₜ F)
    (Φ : E × ℝ → F) (h : Set.EqOn e Φ g.closedLens) :
    g.pushforwardSphereMap e = Φ ∘ graphSphereMap g.lower g.upper := by
  funext p
  have hp : graphSphereMap g.lower g.upper p ∈ g.lowerSheet ∪ g.upperSheet := by
    have hh : graphSphereMap g.lower g.upper p ∈ Set.range (graphSphereMap g.lower g.upper) :=
      Set.mem_range_self p
    rw [range_graphSphereMap g.boundary_eq] at hh
    exact hh
  apply h
  rcases hp with hp | hp
  · exact g.lowerSheet_subset_closedLens hp
  · exact g.upperSheet_subset_closedLens hp

/-- An actual local-chart sphere inherits its embedding from a global
homeomorphic extension that agrees on the closed lens. -/
theorem isEmbedding_localSphere_of_extension [ProperSpace E]
    (g : GraphLens E) (e : (E × ℝ) ≃ₜ F) (Φ : E × ℝ → F)
    (h : Set.EqOn e Φ g.closedLens) :
    Topology.IsEmbedding (Φ ∘ graphSphereMap g.lower g.upper) := by
  rw [← g.pushforwardSphereMap_eq_local e Φ h]
  exact g.isEmbedding_pushforwardSphereMap e

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
