import ExtendibilityPaper.Geometry.TameGrowthCircuit

/-!
# Causal cones under physical-coordinate maps

Sites may share physical positions. These results only map activation
witnesses forwards, and do not require injectivity or a metric on site labels.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry
variable {X Y : Type*}

namespace Gate

def pullback (g : Gate Y) (f : X → Y) : Gate X where
  support := f ⁻¹' g.support
  input := f ⁻¹' g.input
  output := f ⁻¹' g.output
  input_subset := fun _ hx => g.input_subset hx
  output_subset := fun _ hx => g.output_subset hx

end Gate
namespace Layer

def pullback (L : Layer Y) (f : X → Y) : Layer X where
  count := L.count
  gate := fun i => (L.gate i).pullback f
  disjoint := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (L.disjoint hij) hi hj)

/-- A support correspondence can forget labels and need not be injective.
Taking `index := id` gives the equal-count, gatewise support-matched case. -/
def SupportsMap (f : X → Y) (L : Layer X) (K : Layer Y) : Prop :=
  ∃ index : Fin L.count → Fin K.count,
    ∀ i, (L.gate i).support ⊆ f ⁻¹' (K.gate (index i)).support

theorem SupportsMap.backward_subset {f : X → Y} {L : Layer X} {K : Layer Y}
    (h : SupportsMap f L K) {Q : Set X} {S : Set Y} (hQ : Q ⊆ f ⁻¹' S) :
    L.backward Q ⊆ f ⁻¹' K.backward S := by
  obtain ⟨index, hs⟩ := h
  rintro x (hx | ⟨i, hi, z, hzi, hz⟩)
  · exact Or.inl (hQ hx)
  · exact Or.inr ⟨index i, hs i hi, f z, hs i hzi, hQ hz⟩

theorem SupportsMap.image_backward_subset {f : X → Y} {L : Layer X} {K : Layer Y}
    (h : SupportsMap f L K) (Q : Set X) : f '' L.backward Q ⊆ K.backward (f '' Q) := by
  rintro y ⟨x, hx, rfl⟩
  exact h.backward_subset (S := f '' Q) (fun z hz => ⟨z,hz,rfl⟩) hx

theorem pullback_supportsMap (L : Layer Y) (f : X → Y) : SupportsMap f (L.pullback f) L :=
  ⟨id, fun _ => Set.Subset.refl _⟩

theorem pullback_backward_subset (L : Layer Y) (f : X → Y) {Q : Set X} {S : Set Y}
    (hQ : Q ⊆ f ⁻¹' S) : (L.pullback f).backward Q ⊆ f ⁻¹' L.backward S :=
  (L.pullback_supportsMap f).backward_subset hQ

theorem image_pullback_backward_subset (L : Layer Y) (f : X → Y) (Q : Set X) :
    f '' (L.pullback f).backward Q ⊆ L.backward (f '' Q) :=
  (L.pullback_supportsMap f).image_backward_subset Q

end Layer
namespace Circuit

def pullback (C : Circuit Y) (f : X → Y) : Circuit X := C.map (fun L => L.pullback f)

/-- Chronological support correspondences preserve the original parallel depth. -/
abbrev SupportsMap (f : X → Y) (C : Circuit X) (D : Circuit Y) : Prop :=
  List.Forall₂ (Layer.SupportsMap f) C D

theorem SupportsMap.cone_subset {f : X → Y} {C : Circuit X} {D : Circuit Y}
    (h : SupportsMap f C D) {Q : Set X} {S : Set Y} (hQ : Q ⊆ f ⁻¹' S) :
    C.cone Q ⊆ f ⁻¹' D.cone S := by
  induction h with
  | nil => exact hQ
  | cons hL hC ih => exact hL.backward_subset ih

theorem SupportsMap.image_cone_subset {f : X → Y} {C : Circuit X} {D : Circuit Y}
    (h : SupportsMap f C D) (Q : Set X) : f '' C.cone Q ⊆ D.cone (f '' Q) := by
  rintro y ⟨x, hx, rfl⟩
  exact h.cone_subset (S := f '' Q) (fun z hz => ⟨z,hz,rfl⟩) hx

theorem pullback_supportsMap (C : Circuit Y) (f : X → Y) : SupportsMap f (C.pullback f) C := by
  induction C with
  | nil => exact .nil
  | cons L C ih => exact .cons (L.pullback_supportsMap f) ih

theorem pullback_cone_subset (C : Circuit Y) (f : X → Y) {Q : Set X} {S : Set Y}
    (hQ : Q ⊆ f ⁻¹' S) : (C.pullback f).cone Q ⊆ f ⁻¹' C.cone S :=
  (C.pullback_supportsMap f).cone_subset hQ

theorem image_pullback_cone_subset (C : Circuit Y) (f : X → Y) (Q : Set X) :
    f '' (C.pullback f).cone Q ⊆ C.cone (f '' Q) :=
  (C.pullback_supportsMap f).image_cone_subset Q

/-- The radius bound lives on physical coordinates, never on the site type. -/
theorem SupportsMap.cone_near [PseudoMetricSpace Y] {f : X → Y}
    {C : Circuit X} {D : Circuit Y} (h : SupportsMap f C D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : ∀ L ∈ D, L.SupportBound δ)
    {Q : Set X} {S : Set Y} (hQ : Q ⊆ f ⁻¹' S) {x : X} (hx : x ∈ C.cone Q) :
    ∃ y ∈ S, dist (f x) y ≤ (D.length : ℝ) * δ :=
  D.cone_near hδ hD (h.cone_subset hQ hx)

theorem SupportsMap.cone_subset_closedBall [PseudoMetricSpace Y] {f : X → Y}
    {C : Circuit X} {D : Circuit Y} (h : SupportsMap f C D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : ∀ L ∈ D, L.SupportBound δ)
    {Q : Set X} {center : Y} {r : ℝ} (hQ : Q ⊆ f ⁻¹' Metric.closedBall center r) :
    C.cone Q ⊆ f ⁻¹' Metric.closedBall center (r + (D.length : ℝ) * δ) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h.cone_near hδ hD hQ hx
  have hyc : dist y center ≤ r := hy
  change dist (f x) center ≤ r + (D.length : ℝ) * δ
  calc
    dist (f x) center ≤ dist (f x) y + dist y center := dist_triangle _ _ _
    _ ≤ (D.length : ℝ) * δ + r := add_le_add hxy hyc
    _ = r + (D.length : ℝ) * δ := add_comm _ _

end Circuit
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Layer.SupportsMap.backward_subset,
      ``ExtendibilityPaper.Geometry.Circuit.SupportsMap.cone_subset,
      ``ExtendibilityPaper.Geometry.Circuit.pullback_cone_subset,
      ``ExtendibilityPaper.Geometry.Circuit.SupportsMap.cone_near,
      ``ExtendibilityPaper.Geometry.Circuit.SupportsMap.cone_subset_closedBall] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
