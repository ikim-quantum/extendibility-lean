import ExtendibilityPaper.Geometry.CircuitTransfer

/-!
# Physical circuits from injectivity on a source region

A physical map need only be injective on the chosen source region. Restrict
the circuit to that region and then use its injective physical placement.
The construction preserves every layer and gate count. Gates supported
inside the region are unchanged by restriction, including input and output.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*}

/-- The physical image of a restricted source set is its ordinary image
after intersecting with the chosen source region. -/
theorem image_subtype_preimage (V S : Set X) (φ : X → Y) :
    (φ ∘ (Subtype.val : V → X)) '' (Subtype.val ⁻¹' S) = φ '' (V ∩ S) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,⟨x.property,hx⟩,rfl⟩
  · rintro ⟨x,⟨hV,hS⟩,rfl⟩
    exact ⟨⟨x,hV⟩,hS,rfl⟩

namespace Gate

/-- A supported gate loses none of its three sets when restricted to the
chosen source region before taking its physical image. -/
theorem pullback_subtype_image_eq_image (gate : Gate X) (V : Set X) (φ : X → Y)
    (hV : gate.support ⊆ V) :
    (gate.pullback (Subtype.val : V → X)).image (φ ∘ Subtype.val) = gate.image φ := by
  have himage (S : Set X) (hS : S ⊆ V) :
      (φ ∘ (Subtype.val : V → X)) '' (Subtype.val ⁻¹' S) = φ '' S := by
    rw [image_subtype_preimage, Set.inter_eq_right.mpr hS]
  have hs := himage gate.support hV
  have hi := himage gate.input (gate.input_subset.trans hV)
  have ho := himage gate.output (gate.output_subset.trans hV)
  cases gate
  unfold Gate.image Gate.pullback
  congr 1

end Gate

namespace Circuit

theorem injective_subtype_of_injOn (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V) :
    Function.Injective (φ ∘ (Subtype.val : V → X)) := by
  intro x y h
  exact Subtype.ext (hφ x.property y.property h)

/-- Place a circuit physically using only injectivity on the selected
source region. No global injectivity is assumed. -/
def imageOn (C : Circuit X) (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V) : Circuit Y :=
  (C.pullback (Subtype.val : V → X)).image (φ ∘ Subtype.val)
    (injective_subtype_of_injOn V φ hφ)

@[simp]
theorem imageOn_length (C : Circuit X) (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V) :
    (C.imageOn V φ hφ).length = C.length := by
  rw [imageOn, image_length, pullback_length]

theorem imageOn_counts (C : Circuit X) (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V) :
    (C.imageOn V φ hφ).map Layer.count = C.map Layer.count := by
  rw [imageOn, image_counts, pullback_counts]

/-- The physical circuit carries the intersections of the original input
and output regions with the chosen source region to their exact images. -/
theorem Transforms.imageOn {C : Circuit X} {S T : Set X}
    (h : C.Transforms S T) (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V) :
    (C.imageOn V φ hφ).Transforms (φ '' (V ∩ S)) (φ '' (V ∩ T)) := by
  have h' := (h.pullback (Subtype.val : V → X)).image (φ ∘ Subtype.val)
    (injective_subtype_of_injOn V φ hφ)
  change ((C.pullback (Subtype.val : V → X)).image (φ ∘ Subtype.val)
    (injective_subtype_of_injOn V φ hφ)).Transforms _ _
  simpa only [image_subtype_preimage] using h'

/-- Every physical layer comes from the same indexed original layer. -/
theorem imageOn_layer_provenance (C : Circuit X) (V : Set X) (φ : X → Y)
    (hφ : Set.InjOn φ V) {L : Layer Y} (hL : L ∈ C.imageOn V φ hφ) :
    ∃ L₀ ∈ C, L = (L₀.pullback (Subtype.val : V → X)).image (φ ∘ Subtype.val)
      (injective_subtype_of_injOn V φ hφ) := by
  obtain ⟨L₁,hL₁,rfl⟩ := List.mem_map.mp hL
  obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL₁
  exact ⟨L₀,hL₀,rfl⟩

/-- When original supports lie in the chosen region, each physical gate
is literally the original gate's image, with no clipping. -/
theorem imageOn_gate_provenance (C : Circuit X) (V : Set X) (φ : X → Y)
    (hφ : Set.InjOn φ V)
    (hV : ∀ L ∈ C, ∀ i, (L.gate i).support ⊆ V)
    {L : Layer Y} (hL : L ∈ C.imageOn V φ hφ) (i : Fin L.count) :
    ∃ L₀ ∈ C, ∃ i₀ : Fin L₀.count, L.gate i = (L₀.gate i₀).image φ := by
  obtain ⟨L₀,hL₀,rfl⟩ := imageOn_layer_provenance C V φ hφ hL
  exact ⟨L₀,hL₀,i,(L₀.gate i).pullback_subtype_image_eq_image V φ (hV L₀ hL₀ i)⟩

/-- Any property proved for the literal physical images of original gates
holds for every gate in the actual physical circuit. -/
theorem imageOn_gate_property (C : Circuit X) (V : Set X) (φ : X → Y)
    (hφ : Set.InjOn φ V)
    (hV : ∀ L ∈ C, ∀ i, (L.gate i).support ⊆ V)
    (P : Gate Y → Prop) (hP : ∀ L ∈ C, ∀ i, P ((L.gate i).image φ)) :
    ∀ L ∈ C.imageOn V φ hφ, ∀ i, P (L.gate i) := by
  intro L hL i
  obtain ⟨L₀,hL₀,i₀,heq⟩ := imageOn_gate_provenance C V φ hφ hV hL i
  rw [heq]
  exact hP L₀ hL₀ i₀

/-- A disjoint physical core is retained throughout the same physical
circuit without adding layers or changing any original supported gate. -/
theorem Transforms.imageOn_union_untouched {C : Circuit X} {S T : Set X}
    (h : C.Transforms S T) (V : Set X) (φ : X → Y) (hφ : Set.InjOn φ V)
    (hV : ∀ L ∈ C, ∀ i, (L.gate i).support ⊆ V) {K : Set Y}
    (hK : ∀ L ∈ C, ∀ i, Disjoint K (φ '' (L.gate i).support)) :
    (C.imageOn V φ hφ).Transforms (φ '' (V ∩ S) ∪ K) (φ '' (V ∩ T) ∪ K) := by
  apply (h.imageOn V φ hφ).union_untouched
  exact imageOn_gate_property C V φ hφ hV (fun gate => Disjoint K gate.support) hK

end Circuit
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.Gate.pullback_subtype_image_eq_image,
      ``ExtendibilityPaper.Geometry.Circuit.imageOn_length,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.imageOn,
      ``ExtendibilityPaper.Geometry.Circuit.imageOn_gate_provenance,
      ``ExtendibilityPaper.Geometry.Circuit.imageOn_gate_property,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.imageOn_union_untouched] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
