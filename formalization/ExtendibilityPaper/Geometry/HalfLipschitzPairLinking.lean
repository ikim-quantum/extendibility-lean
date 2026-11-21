import ExtendibilityPaper.Geometry.HalfLipschitzPairGauss
import ExtendibilityPaper.Geometry.HalfLipschitzPairEmbedding
import ExtendibilityPaper.Geometry.SphereLinkingInterior

/-!
# The manuscript's microscopic family via the linking-degree interior

The manuscript (`def:BCDE-region-recipe`, `def:Lambda-micro`) defines, for a sphere map
`f = (f₋, f₊)` and `a > 0`,
`E = Ba_a(f(S₋)) ∩ Ba_a(f(S₊))`, `B = Ba_a(f(S₋)) \ E`, `D = Ba_a(f(S₊)) \ E`,
`C = Int(S, f) \ Ba_a(f(S))`, where `Ba_a` is the *open* `a`-neighbourhood, `S_∓` are the
*closed* lower/upper hemispheres (equator included), and
`Int(S, f) = {x ∉ f(S) : lk(f, x) ≠ 0}`.

Mathlib has no Brouwer degree, so `SphereDegree` (see `SphereLinkingInterior.lean`) abstracts
it: homotopy invariance, constants have degree `0`, homeomorphisms have nonzero degree. All
theorems below hold for **every** such degree theory, in particular for the genuine linking
number. We prove

* `HalfLipschitzPair.interior_eq_linkingInterior`: the intrinsic bounded-component interior of a
  half-Lipschitz pair equals the linking interior (and the homotopy interior);
* `manuscriptPairConfiguration D p a = p.configuration a` for all `a` (no positivity needed);
* `manuscriptConfigurations n D r₀ r₁ = halfLipschitzConfigurations n r₀ r₁`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

/-- The glued sphere map as a bundled continuous map. -/
def sphereMapCM : C(UnitSphere (Ambient n), Ambient (n+1)) :=
  ⟨p.sphereMap, p.continuous_sphereMap⟩

theorem sphereMapCM_apply (z : UnitSphere (Ambient n)) :
    p.sphereMapCM z = gluedDiskSphereMap p.lower p.upper z := rfl

theorem homeoCM_eq_toContinuousMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : homeoCM e = e.toContinuousMap := rfl

/-- Points of the interior avoid the boundary. -/
theorem notMem_boundary_of_mem_interior {x : Ambient (n+1)} (hx : x ∈ p.interior) :
    x ∉ p.boundary := hx.1

/-- Dichotomy for the Gauss map of the glued sphere, relative to the canonical
parametrization `sphereHomeoAmbient n`. -/
theorem gauss_dichotomy (x : Ambient (n+1)) (h : ∀ z, p.sphereMapCM z ≠ x) :
    (gaussMap p.sphereMapCM x h).Nullhomotopic ∨
      ∃ e : Sph (Ambient (n+1)) ≃ₜ Sph (Ambient (n+1)),
        ((gaussMap p.sphereMapCM x h).comp
          (sphereHomeoAmbient n).symm.toContinuousMap).Homotopic e.toContinuousMap := by
  by_cases hx : x ∈ p.interior
  · right
    obtain ⟨L, hL⟩ := p.exists_homeomorph_homotopic_gaussMap p.sphereMapCM
      (fun _ => rfl) x h hx
    refine ⟨L, ?_⟩
    have := ContinuousMap.Homotopic.comp hL
      (ContinuousMap.Homotopic.refl (sphereHomeoAmbient n).symm.toContinuousMap)
    have e : ((homeoCM L).comp (homeoCM (sphereHomeoAmbient n))).comp
        (sphereHomeoAmbient n).symm.toContinuousMap = L.toContinuousMap := by
      ext z; simp [homeoCM]
    rwa [e] at this
  · left
    by_contra hn
    exact hx ((p.mem_interior_iff_not_nullhomotopic p.sphereMapCM (fun _ => rfl) x h).mpr hn)

/-- The intrinsic interior equals the homotopy interior of the glued sphere map. -/
theorem interior_eq_homotopyInterior : p.interior = homotopyInterior p.sphereMapCM := by
  ext x
  constructor
  · intro hx
    have h := p.sphere_ne_of_not_mem_boundary p.sphereMapCM (fun _ => rfl) hx.1
    exact ⟨h, (p.mem_interior_iff_not_nullhomotopic p.sphereMapCM (fun _ => rfl) x h).mp hx⟩
  · rintro ⟨h, hn⟩
    exact (p.mem_interior_iff_not_nullhomotopic p.sphereMapCM (fun _ => rfl) x h).mpr hn

/-- **Interior = linking interior.** For every abstract degree theory `D` on the unit sphere
of `ℝ^{n+1}` (in particular the Brouwer degree), the bounded-component interior of a
half-Lipschitz pair is the set of points off the sphere with nonzero linking degree. -/
theorem interior_eq_linkingInterior (D : SphereDegree (Ambient (n+1))) :
    p.interior = linkingInterior D p.sphereMapCM (sphereHomeoAmbient n) := by
  rw [p.interior_eq_homotopyInterior]
  exact ((linkingInterior_eq_homotopyInterior_of_dichotomy D p.sphereMapCM
    (sphereHomeoAmbient n) (fun x h => p.gauss_dichotomy x h)).1).symm

/-- Points on the boundary are not in the linking interior. -/
theorem notMem_linkingInterior_of_mem_boundary (D : SphereDegree (Ambient (n+1)))
    {x : Ambient (n+1)} (hx : x ∈ p.boundary) :
    x ∉ linkingInterior D p.sphereMapCM (sphereHomeoAmbient n) := by
  rw [← p.interior_eq_linkingInterior D]
  exact fun h => h.1 hx

/-- The image of the closed lower hemisphere is the lower sheet. -/
theorem image_lowerHemisphere : p.sphereMap '' lowerHemisphere = p.lowerSheet := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v.val.snd ≤ 0 := hv
    refine ⟨v.val.fst, mem_closedBall_zero_iff.mpr (sphere_fst_norm_le v), ?_⟩
    change p.lower v.val.fst = if v.val.snd ≤ 0 then p.lower v.val.fst else p.upper v.val.fst
    exact (ite_eq_left_iff.mpr (fun h => absurd hv' h)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨lowerSpherePoint x (mem_closedBall_zero_iff.mp hx), lowerSpherePoint_mem _ _,
      gluedDiskSphereMap_lowerSpherePoint p.lower p.upper x _⟩

/-- The image of the closed upper hemisphere is the upper sheet (the rim agreement handles the
equator). -/
theorem image_upperHemisphere : p.sphereMap '' upperHemisphere = p.upperSheet := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : 0 ≤ v.val.snd := hv
    refine ⟨v.val.fst, mem_closedBall_zero_iff.mpr (sphere_fst_norm_le v), ?_⟩
    change p.upper v.val.fst = if v.val.snd ≤ 0 then p.lower v.val.fst else p.upper v.val.fst
    split_ifs with h0
    · have h00 : v.val.snd = 0 := le_antisymm h0 hv'
      have hs := sphere_norm_sq v
      rw [h00] at hs
      have hn : ‖v.val.fst‖ = 1 := by
        have : ‖v.val.fst‖ ^ 2 = 1 := by simpa using hs
        nlinarith [norm_nonneg v.val.fst]
      exact (p.rim (mem_sphere_zero_iff_norm.mpr hn)).symm
    · rfl
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨upperSpherePoint x (mem_closedBall_zero_iff.mp hx), upperSpherePoint_mem _ _,
      gluedDiskSphereMap_upperSpherePoint p.lower p.upper
        (fun _ hx => p.rim (mem_sphere_zero_iff_norm.mpr hx)) x _⟩

end HalfLipschitzPair

theorem thickening_image_sphereMap_subset {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)
    (S : Set (UnitSphere (Ambient n))) (a : ℝ) :
    thickening a (p.sphereMap '' S) ⊆ thickening a (range p.sphereMap) := by
  apply Metric.thickening_subset_of_subset
  rintro _ ⟨z, -, rfl⟩
  exact ⟨z, rfl⟩

/-- Two configurations with the same four regions are equal. -/
theorem Configuration.ext_regions {X : Type*} {q r : Configuration X}
    (hB : q.B = r.B) (hC : q.C = r.C) (hD : q.D = r.D) (hE : q.E = r.E) : q = r := by
  cases q; cases r; simp_all

/-- The manuscript's `λ(a, f) = (B, C, D, E)` (`def:BCDE-region-recipe`), written literally for
the glued sphere map `f` of a half-Lipschitz pair: `Ba_a` is the open thickening, `S_∓` are the
closed hemispheres, and the interior is the linking interior `{x ∉ f(S) : lk(f,x) ≠ 0}` for the
degree theory `D`. -/
def manuscriptPairConfiguration {n : ℕ} {R : ℝ} (D : SphereDegree (Ambient (n+1)))
    (p : HalfLipschitzPair n R) (a : ℝ) : Configuration (Ambient (n+1)) where
  B := thickening a (p.sphereMap '' lowerHemisphere) \
    (thickening a (p.sphereMap '' lowerHemisphere) ∩ thickening a (p.sphereMap '' upperHemisphere))
  C := linkingInterior D p.sphereMapCM (HalfLipschitzPair.sphereHomeoAmbient n) \ thickening a (range p.sphereMap)
  D := thickening a (p.sphereMap '' upperHemisphere) \
    (thickening a (p.sphereMap '' lowerHemisphere) ∩ thickening a (p.sphereMap '' upperHemisphere))
  E := thickening a (p.sphereMap '' lowerHemisphere) ∩ thickening a (p.sphereMap '' upperHemisphere)
  disjoint_BC := by
    apply disjoint_left.mpr; intro x hx hy
    exact hy.2 (thickening_image_sphereMap_subset p _ a hx.1)
  disjoint_BD := by
    apply disjoint_left.mpr; intro x hx hy
    exact hx.2 ⟨hx.1, hy.1⟩
  disjoint_BE := by
    apply disjoint_left.mpr; intro x hx hy
    exact hx.2 hy
  disjoint_CD := by
    apply disjoint_left.mpr; intro x hx hy
    exact hx.2 (thickening_image_sphereMap_subset p _ a hy.1)
  disjoint_CE := by
    apply disjoint_left.mpr; intro x hx hy
    exact hx.2 (thickening_image_sphereMap_subset p _ a hy.1)
  disjoint_DE := by
    apply disjoint_left.mpr; intro x hx hy
    exact hx.2 hy

/-- **Main equality.** The literal manuscript recipe with the linking interior agrees with the
Lean configuration `p.configuration a` (open thickenings of the two closed sheets and the
intrinsic bounded-component interior), for every degree theory `D` and every `a` (no `a > 0`
is needed). -/
theorem manuscriptPairConfiguration_eq {n : ℕ} {R : ℝ} (D : SphereDegree (Ambient (n+1)))
    (p : HalfLipschitzPair n R) (a : ℝ) :
    manuscriptPairConfiguration D p a = p.configuration a := by
  apply Configuration.ext_regions
  · simp only [manuscriptPairConfiguration, HalfLipschitzPair.configuration,
      Configuration.fromRegions, HalfLipschitzPair.image_lowerHemisphere,
      HalfLipschitzPair.image_upperHemisphere]
    ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  · have hr : thickening a (range p.sphereMap) =
        thickening a p.lowerSheet ∪ thickening a p.upperSheet := by
      rw [HalfLipschitzPair.range_sphereMap, HalfLipschitzPair.boundary, thickening_union]
    simp only [manuscriptPairConfiguration, HalfLipschitzPair.configuration,
      Configuration.fromRegions, hr, ← p.interior_eq_linkingInterior D]
  · simp only [manuscriptPairConfiguration, HalfLipschitzPair.configuration,
      Configuration.fromRegions, HalfLipschitzPair.image_lowerHemisphere,
      HalfLipschitzPair.image_upperHemisphere]
    ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  · simp only [manuscriptPairConfiguration, HalfLipschitzPair.configuration,
      Configuration.fromRegions, HalfLipschitzPair.image_lowerHemisphere,
      HalfLipschitzPair.image_upperHemisphere]

/-- The manuscript's `Λ(r₀, r₁)`: configurations `λ(r₀, f)` for `f ∈ Δ(r₁)`, with `Δ(r₁)`
modelled by `HalfLipschitzPair n r₁`, and interiors given by the linking degree `D`. -/
def manuscriptConfigurations (n : ℕ) (D : SphereDegree (Ambient (n+1))) (r₀ r₁ : ℝ) :
    Set (Configuration (Ambient (n+1))) :=
  {c | ∃ p : HalfLipschitzPair n r₁, c = manuscriptPairConfiguration D p r₀}

/-- The literal manuscript family equals the Lean family, for every degree theory. -/
theorem manuscriptConfigurations_eq (n : ℕ) (D : SphereDegree (Ambient (n+1))) (r₀ r₁ : ℝ) :
    manuscriptConfigurations n D r₀ r₁ = halfLipschitzConfigurations n r₀ r₁ := by
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, manuscriptPairConfiguration_eq D p r₀⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, (manuscriptPairConfiguration_eq D p r₀).symm⟩

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_homotopyInterior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_linkingInterior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.image_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.image_upperHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.manuscriptPairConfiguration_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.manuscriptConfigurations_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
