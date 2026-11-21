import ExtendibilityPaper.Geometry.TameGrowthCausalPullback
import ExtendibilityPaper.Geometry.TameGrowthSourceGate

/-!
# Transfer of geometric circuits between source regions

Pullback works for arbitrary maps. Injective placement preserves an entire
parallel circuit, including its layer counts and its exact backwards cones.
An untouched region can be retained throughout the same circuit. These are
set-theoretic statements: no metric or injectivity of physical positions is
required.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*}

namespace Gate

theorem Transforms.pullback {g : Gate Y} {S T : Set Y}
    (h : g.Transforms S T) (f : X → Y) :
    (g.pullback f).Transforms (f ⁻¹' S) (f ⁻¹' T) := by
  exact ⟨fun _ hx => h.1 hx, fun _ hx => h.2.1 hx, fun _ hx => h.2.2 hx⟩

theorem Transforms.image {g : Gate X} {S T : Set X}
    (h : g.Transforms S T) (e : X → Y) (he : Function.Injective e) :
    (g.image e).Transforms (e '' S) (e '' T) := by
  refine ⟨Set.image_mono h.1, ?_, ?_⟩
  · rintro y ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
    have : z = x := he hzx
    subst z
    exact ⟨x, h.2.1 ⟨hx, hz⟩, rfl⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hg⟩
    have hxs : x ∉ g.support := fun hxg => hg ⟨x, hxg, rfl⟩
    exact ⟨⟨x, (h.2.2 ⟨hx, hxs⟩).1, rfl⟩, hg⟩

/-- The same unused region is retained at both ends of a gate. -/
theorem Transforms.union_untouched {g : Gate X} {S T K : Set X}
    (h : g.Transforms S T) (hK : Disjoint K g.support) :
    g.Transforms (S ∪ K) (T ∪ K) := by
  refine ⟨fun _ hx => Or.inl (h.1 hx), ?_, ?_⟩
  · rintro x ⟨hx, hg⟩
    rcases hx with hx | hx
    · exact h.2.1 ⟨hx, hg⟩
    · exact (Set.disjoint_left.mp hK hx hg).elim
  · rintro x ⟨hx, hg⟩
    rcases hx with hx | hx
    · exact ⟨Or.inl (h.2.2 ⟨hx, hg⟩).1, hg⟩
    · exact ⟨Or.inr hx, hg⟩

end Gate

namespace Layer

/-- Injective placement retains the original parallel gate indexing. -/
def image (L : Layer X) (e : X → Y) (he : Function.Injective e) : Layer Y where
  count := L.count
  gate i := (L.gate i).image e
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have : z = x := he hzx
    subst z
    exact Set.disjoint_left.mp (L.disjoint hij) hx hz

@[simp] theorem image_count (L : Layer X) (e : X → Y) (he : Function.Injective e) :
    (L.image e he).count = L.count := rfl

@[simp] theorem pullback_count (L : Layer Y) (f : X → Y) :
    (L.pullback f).count = L.count := rfl

theorem combined_pullback (L : Layer Y) (f : X → Y) :
    (L.pullback f).combined = L.combined.pullback f := by
  unfold combined pullback Gate.pullback
  congr 1 <;> simp only [Set.preimage_iUnion]

theorem combined_image (L : Layer X) (e : X → Y) (he : Function.Injective e) :
    (L.image e he).combined = L.combined.image e := by
  unfold combined image Gate.image
  congr 1 <;> simp only [Set.image_iUnion]

theorem Transforms.pullback {L : Layer Y} {S T : Set Y}
    (h : L.Transforms S T) (f : X → Y) :
    (L.pullback f).Transforms (f ⁻¹' S) (f ⁻¹' T) := by
  change (L.pullback f).combined.Transforms _ _
  rw [combined_pullback]
  exact Gate.Transforms.pullback h f

theorem Transforms.image {L : Layer X} {S T : Set X}
    (h : L.Transforms S T) (e : X → Y) (he : Function.Injective e) :
    (L.image e he).Transforms (e '' S) (e '' T) := by
  change (L.image e he).combined.Transforms _ _
  rw [combined_image]
  exact Gate.Transforms.image h e he

theorem disjoint_combined_support {L : Layer X} {K : Set X}
    (hK : ∀ i, Disjoint K (L.gate i).support) : Disjoint K L.combined.support := by
  apply Set.disjoint_left.mpr
  intro x hx hg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
  exact Set.disjoint_left.mp (hK i) hx hi

theorem Transforms.union_untouched {L : Layer X} {S T K : Set X}
    (h : L.Transforms S T) (hK : ∀ i, Disjoint K (L.gate i).support) :
    L.Transforms (S ∪ K) (T ∪ K) :=
  Gate.Transforms.union_untouched h (disjoint_combined_support hK)

theorem image_supportsMap (L : Layer X) (e : X → Y) (he : Function.Injective e) :
    SupportsMap e L (L.image e he) :=
  ⟨id, fun _ x hx => ⟨x, hx, rfl⟩⟩

/-- Physical support control is unchanged by a source-coordinate placement.
Neither physical map needs to be injective. -/
theorem SupportsMap.image {Z : Type*} {f : X → Z} {g : Y → Z}
    {L : Layer X} {P : Layer Z} (h : SupportsMap f L P)
    (e : X → Y) (he : Function.Injective e) (hmap : ∀ x, g (e x) = f x) :
    SupportsMap g (L.image e he) P := by
  obtain ⟨index, hs⟩ := h
  refine ⟨index, ?_⟩
  rintro i y ⟨x, hx, rfl⟩
  change g (e x) ∈ (P.gate (index i)).support
  rw [hmap]
  exact hs i hx

theorem SupportsMap.pullback {Z : Type*} {f : Y → Z}
    {L : Layer Y} {P : Layer Z} (h : SupportsMap f L P) (r : X → Y) :
    SupportsMap (f ∘ r) (L.pullback r) P := by
  obtain ⟨index, hs⟩ := h
  exact ⟨index, fun i _ hx => hs i hx⟩

/-- A faithful placement carries the backwards layer exactly, including the
activation witnesses, rather than merely bounding it from above. -/
theorem backward_image (L : Layer X) (e : X → Y) (he : Function.Injective e)
    (S : Set X) :
    (L.image e he).backward (e '' S) = e '' L.backward S := by
  apply Set.Subset.antisymm
  · rintro y (hy | ⟨i, ⟨x, hx, rfl⟩, z, ⟨w, hw, hwz⟩, v, hv, hvz⟩)
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Or.inl hx, rfl⟩
    · have hwv : w = v := he (hwz.trans hvz.symm)
      subst v
      exact ⟨x, Or.inr ⟨i, hx, w, hw, hv⟩, rfl⟩
  · exact (L.image_supportsMap e he).image_backward_subset S

theorem backward_union_untouched (L : Layer X) (S K : Set X)
    (hK : ∀ i, Disjoint K (L.gate i).support) :
    L.backward (S ∪ K) = L.backward S ∪ K := by
  ext x
  constructor
  · rintro ((hx | hx) | ⟨i, hi, y, hy, hys | hyK⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr ⟨i, hi, y, hy, hys⟩)
    · exact (Set.disjoint_left.mp (hK i) hyK hy).elim
  · rintro (hx | hx)
    · exact L.backward_mono Set.subset_union_left hx
    · exact Or.inl (Or.inr hx)

end Layer

namespace Circuit

/-- Place every parallel layer without serialization or added gates. -/
def image (C : Circuit X) (e : X → Y) (he : Function.Injective e) : Circuit Y :=
  C.map (fun L => L.image e he)

@[simp] theorem image_length (C : Circuit X) (e : X → Y) (he : Function.Injective e) :
    (C.image e he).length = C.length := List.length_map _

@[simp] theorem pullback_length (C : Circuit Y) (f : X → Y) :
    (C.pullback f).length = C.length := List.length_map _

theorem image_counts (C : Circuit X) (e : X → Y) (he : Function.Injective e) :
    (C.image e he).map Layer.count = C.map Layer.count := by
  simp only [image, List.map_map, Function.comp_def, Layer.image_count]

theorem pullback_counts (C : Circuit Y) (f : X → Y) :
    (C.pullback f).map Layer.count = C.map Layer.count := by
  simp only [pullback, List.map_map, Function.comp_def, Layer.pullback_count]

theorem Transforms.pullback {C : Circuit Y} {S T : Set Y}
    (h : C.Transforms S T) (f : X → Y) :
    (C.pullback f).Transforms (f ⁻¹' S) (f ⁻¹' T) := by
  induction h with
  | nil S => exact .nil _
  | cons hL hC ih => exact .cons (Layer.Transforms.pullback hL f) ih

theorem Transforms.image {C : Circuit X} {S T : Set X}
    (h : C.Transforms S T) (e : X → Y) (he : Function.Injective e) :
    (C.image e he).Transforms (e '' S) (e '' T) := by
  induction h with
  | nil S => exact .nil _
  | cons hL hC ih => exact .cons (Layer.Transforms.image hL e he) ih

/-- Carry a common untouched core through the original circuit. -/
theorem Transforms.union_untouched {C : Circuit X} {S T K : Set X}
    (h : C.Transforms S T)
    (hK : ∀ L ∈ C, ∀ i, Disjoint K (L.gate i).support) :
    C.Transforms (S ∪ K) (T ∪ K) := by
  induction h with
  | nil S => exact .nil _
  | @cons L C S Z T hL hC ih =>
    exact .cons (Layer.Transforms.union_untouched hL (hK L (by simp)))
      (ih (fun L hL => hK L (by simp [hL])))

/-- Place the circuit in a larger source and retain its disjoint original core. -/
theorem Transforms.image_union_untouched {C : Circuit X} {S T : Set X} {K : Set Y}
    (h : C.Transforms S T) (e : X → Y) (he : Function.Injective e)
    (hK : ∀ L ∈ C, ∀ i, Disjoint K (e '' (L.gate i).support)) :
    (C.image e he).Transforms (e '' S ∪ K) (e '' T ∪ K) := by
  apply Transforms.union_untouched (h.image e he)
  intro L hL
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
  exact hK L₀ hL₀

theorem image_supportsMap (C : Circuit X) (e : X → Y) (he : Function.Injective e) :
    SupportsMap e C (C.image e he) := by
  induction C with
  | nil => exact .nil
  | cons L C ih => exact .cons (L.image_supportsMap e he) ih

theorem SupportsMap.image {Z : Type*} {f : X → Z} {g : Y → Z}
    {C : Circuit X} {P : Circuit Z} (h : SupportsMap f C P)
    (e : X → Y) (he : Function.Injective e) (hmap : ∀ x, g (e x) = f x) :
    SupportsMap g (C.image e he) P := by
  induction h with
  | nil => exact .nil
  | cons hL hC ih => exact .cons (hL.image e he hmap) ih

theorem SupportsMap.pullback {Z : Type*} {f : Y → Z}
    {C : Circuit Y} {P : Circuit Z} (h : SupportsMap f C P) (r : X → Y) :
    SupportsMap (f ∘ r) (C.pullback r) P := by
  induction h with
  | nil => exact .nil
  | cons hL hC ih => exact .cons (hL.pullback r) ih

theorem cone_image (C : Circuit X) (e : X → Y) (he : Function.Injective e)
    (S : Set X) : (C.image e he).cone (e '' S) = e '' C.cone S := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change (L.image e he).backward (cone (image C e he) (e '' S)) =
      e '' L.backward (cone C S)
    rw [ih, L.backward_image]

theorem cone_union_untouched (C : Circuit X) (S K : Set X)
    (hK : ∀ L ∈ C, ∀ i, Disjoint K (L.gate i).support) :
    C.cone (S ∪ K) = C.cone S ∪ K := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change L.backward (cone C (S ∪ K)) = L.backward (cone C S) ∪ K
    rw [ih (fun L hL => hK L (by simp [hL]))]
    exact L.backward_union_untouched _ _ (hK L (by simp))

theorem cone_image_union_untouched (C : Circuit X) (e : X → Y)
    (he : Function.Injective e) (S : Set X) (K : Set Y)
    (hK : ∀ L ∈ C, ∀ i, Disjoint K (e '' (L.gate i).support)) :
    (C.image e he).cone (e '' S ∪ K) = e '' C.cone S ∪ K := by
  rw [cone_union_untouched, cone_image]
  intro L hL
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
  exact hK L₀ hL₀

end Circuit

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Gate.Transforms.pullback,
      ``ExtendibilityPaper.Geometry.Gate.Transforms.image,
      ``ExtendibilityPaper.Geometry.Layer.backward_image,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.pullback,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.image,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.union_untouched,
      ``ExtendibilityPaper.Geometry.Circuit.Transforms.image_union_untouched,
      ``ExtendibilityPaper.Geometry.Circuit.SupportsMap.image,
      ``ExtendibilityPaper.Geometry.Circuit.cone_image,
      ``ExtendibilityPaper.Geometry.Circuit.cone_image_union_untouched] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
