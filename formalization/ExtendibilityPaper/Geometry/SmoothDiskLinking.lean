import ExtendibilityPaper.Geometry.SmoothDiskGauss
import ExtendibilityPaper.Geometry.SphereLinkingInterior

/-!
# The manuscript's smooth target with the linking-degree interior

`def:BCDE-region-recipe` defines `λ(a, f) = (B, C, D, E)` for a continuous `f : S^{d-1} → ℝ^d` by
`E = Ba_a(f S₋) ∩ Ba_a(f S₊)`, `B = Ba_a(f S₋) \ E`, `D = Ba_a(f S₊) \ E` and
`C = Int(S^{d-1}, f) \ Ba_a(f(S^{d-1}))`, where `Int` consists of the points off `f(S)` of
nonzero linking number (degree of the Gauss map).

For `f = F|∂D` of a smooth embedded closed disk `F` we prove, for **every** abstract degree
theory `D : SphereDegree (Ambient d)`, that this linking interior is the physical interior
`interior F.image`, and hence that the literal manuscript configuration
`manuscriptSmoothConfiguration D F i a` equals the native `F.configuration i a`.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open MicroRecipe SmoothDiskGauss RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The image minus the boundary sphere lies in the interior of the image. -/
theorem image_diff_boundary_subset_interior :
    F.image \ range F.boundaryMap ⊆ interior F.image := by
  intro x ⟨hx, hb⟩
  by_contra hi
  apply hb
  rw [F.boundaryMap_range_eq_frontier, frontier, F.isClosed_image.closure_eq]
  exact ⟨hx, hi⟩

/-- Dichotomy for the Gauss map of the boundary sphere. -/
theorem gaussBoundary_dichotomy (x : Ambient d) (h : ∀ p, F.boundaryContinuous p ≠ x) :
    (gaussMap F.boundaryContinuous x h).Nullhomotopic ∨
      ∃ e : Sph (Ambient d) ≃ₜ Sph (Ambient d),
        ((gaussMap F.boundaryContinuous x h).comp
          (sphereParam d).symm.toContinuousMap).Homotopic e.toContinuousMap := by
  have hx : x ∉ range F.boundaryMap := fun ⟨p, hp⟩ => h p hp
  by_cases hxi : x ∈ interior F.image
  · right
    obtain ⟨L, hL⟩ := F.exists_gaussBoundary_homotopic_homeomorph x hx hxi
    refine ⟨L, ?_⟩
    have h2 : ((F.gaussBoundary x hx).comp (sphereParam d).symm.toContinuousMap).Homotopic
        (((L : C(Sph d, Sph d)).comp (sphereParam d : C(RoundBall.Boundary d, Sph d))).comp
          (sphereParam d).symm.toContinuousMap) := by
      obtain ⟨H⟩ := hL
      exact ⟨H.compContinuousMap _⟩
    have : ((L : C(Sph d, Sph d)).comp (sphereParam d : C(RoundBall.Boundary d, Sph d))).comp
        (sphereParam d).symm.toContinuousMap = L.toContinuousMap := by
      ext v; simp [Homeomorph.toContinuousMap]
    rw [this] at h2
    exact h2
  · left
    have hxm : x ∉ F.image := fun hm => hxi (F.image_diff_boundary_subset_interior ⟨hm, hx⟩)
    exact F.gaussBoundary_nullhomotopic_of_not_mem_image x hx hxm

/-- The physical interior is the homotopy interior (Gauss map not nullhomotopic). -/
theorem interior_image_eq_homotopyInterior :
    interior F.image = homotopyInterior F.boundaryContinuous := by
  ext x
  constructor
  · intro hxi
    have hx := F.not_mem_range_boundaryMap_of_mem_interior hxi
    exact ⟨fun p hp => hx ⟨p, hp⟩, (F.mem_interior_image_iff_not_nullhomotopic x hx).mp hxi⟩
  · rintro ⟨h, hn⟩
    exact (F.mem_interior_image_iff_not_nullhomotopic x (fun ⟨p, hp⟩ => h p hp)).mpr hn

/-- **The linking interior of `F|∂D` is the physical interior**, for every abstract degree. -/
theorem interior_image_eq_linkingInterior (D : SphereDegree (Ambient d)) :
    interior F.image = linkingInterior D F.boundaryContinuous (sphereParam d) := by
  have hd := (linkingInterior_eq_homotopyInterior_of_dichotomy D F.boundaryContinuous
    (sphereParam d) (fun x h => F.gaussBoundary_dichotomy x h)).1
  rw [hd]
  exact F.interior_image_eq_homotopyInterior

/-- The literal manuscript configuration `λ(a, f)` for `f = F|∂D`, with closed coordinate
hemispheres `S₋ = {n_i ≤ 0}`, `S₊ = {n_i ≥ 0}`, open thickenings, and `Int` the linking-degree
interior for the degree theory `D`. (The manuscript fixes one splitting; here any coordinate
`i : Fin d` is allowed, a generalization.) -/
def manuscriptSmoothConfiguration (D : SphereDegree (Ambient d)) (i : Fin d) (a : ℝ) :
    Configuration (Ambient d) := by
  let f := F.boundaryContinuous
  let BE := thickening a (f '' lowerHemisphere i)
  let DE := thickening a (f '' upperHemisphere i)
  let E := BE ∩ DE
  have hU : thickening a (range f) = BE ∪ DE := by
    rw [← image_univ, ← lowerHemisphere_union_upperHemisphere i, image_union, thickening_union]
  refine ⟨BE \ E,
    linkingInterior D f (sphereParam d) \ thickening a (range f), DE \ E, E,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply disjoint_left.mpr <;> intro x hx hy <;> simp_all [E]

/-- **The manuscript target equals the native configuration.** -/
theorem manuscriptSmoothConfiguration_eq (D : SphereDegree (Ambient d)) (i : Fin d) (a : ℝ) :
    F.manuscriptSmoothConfiguration D i a = F.configuration i a := by
  have hI := F.interior_image_eq_linkingInterior D
  have hr : range F.boundaryContinuous = range F.boundaryMap := rfl
  have hB : (F.manuscriptSmoothConfiguration D i a).B = (F.configuration i a).B := by
    ext x
    simp only [manuscriptSmoothConfiguration, configuration]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  have hC : (F.manuscriptSmoothConfiguration D i a).C = (F.configuration i a).C := by
    rw [F.configuration_C, hI]
    show linkingInterior D F.boundaryContinuous (sphereParam d) \
      thickening a (range F.boundaryContinuous) = _
    rw [hr]
  have hD : (F.manuscriptSmoothConfiguration D i a).D = (F.configuration i a).D := by
    ext x
    simp only [manuscriptSmoothConfiguration, configuration]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩
  have hE : (F.manuscriptSmoothConfiguration D i a).E = (F.configuration i a).E := rfl
  revert hB hC hD hE
  cases F.manuscriptSmoothConfiguration D i a
  cases F.configuration i a
  intro hB hC hD hE
  simp only at hB hC hD hE
  subst hB hC hD hE
  rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_eq_linkingInterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_eq_homotopyInterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.manuscriptSmoothConfiguration,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.manuscriptSmoothConfiguration_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
