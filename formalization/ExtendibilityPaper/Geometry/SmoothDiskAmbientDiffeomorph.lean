import ExtendibilityPaper.Geometry.SmoothDiskRecipe
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Smooth disks obtained from actual ambient diffeomorphisms

Restriction to the genuine closed-unit-disk manifold preserves the actual
injective differential at boundary points. Boundary, hemispheres and equator
are literal images, with no reparametrization or reach certificate assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d]

/-- Postcomposition preserves a genuine smooth disk embedding. -/
def postcompose (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) : SmoothDiskEmbedding d where
  map := ⟨e ∘ F.map,e.contMDiff.comp F.map.contMDiff⟩
  injective := e.injective.comp F.injective
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (e ∘ F.map) x)
    rw [mfderiv_comp x (e.mdifferentiable (by simp) (F.map x))
      (F.map.contMDiff.mdifferentiable (by simp) x)]
    exact ((e.mfderivToContinuousLinearEquiv (by simp) (F.map x)).injective).comp
      (F.differential_injective x)

@[simp] theorem postcompose_map (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (x : RoundBall.Source d) :
    (F.postcompose e).map x=e (F.map x) := rfl

@[simp] theorem postcompose_boundaryMap (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (x : RoundBall.Boundary d) :
    (F.postcompose e).boundaryMap x=e (F.boundaryMap x) := rfl

@[simp] theorem postcompose_image (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    (F.postcompose e).image=e '' F.image := by
  exact Set.range_comp e F.map

@[simp] theorem postcompose_lowerPatch (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (F.postcompose e).lowerPatch i=e '' F.lowerPatch i := by
  change (e ∘ F.boundaryMap) '' RoundBall.lowerHemisphere i = _
  exact (Set.image_image e F.boundaryMap _).symm
@[simp] theorem postcompose_upperPatch (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (F.postcompose e).upperPatch i=e '' F.upperPatch i := by
  change (e ∘ F.boundaryMap) '' RoundBall.upperHemisphere i = _
  exact (Set.image_image e F.boundaryMap _).symm
@[simp] theorem postcompose_equator (F : SmoothDiskEmbedding d)
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (F.postcompose e).equator i=e '' F.equator i := by
  change (e ∘ F.boundaryMap) '' RoundBall.coordinateEquator i = _
  exact (Set.image_image e F.boundaryMap _).symm

/-- Restriction of a global smooth ambient diffeomorphism to the unit disk. -/
def ofAmbientDiffeomorph
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) : SmoothDiskEmbedding d :=
  (round (0:Ambient d) 1 (by norm_num)).postcompose e

@[simp] theorem ofAmbientDiffeomorph_apply
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (x : RoundBall.Source d) :
    (ofAmbientDiffeomorph e).map x=e x.val := by
  change e (0+(1:ℝ) • x.val)=e x.val
  simp

@[simp] theorem ofAmbientDiffeomorph_boundary_apply
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (x : RoundBall.Boundary d) :
    (ofAmbientDiffeomorph e).boundaryMap x=e x.val :=
  ofAmbientDiffeomorph_apply e (RoundBall.boundaryInclusion d x)

@[simp] theorem ofAmbientDiffeomorph_image
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    (ofAmbientDiffeomorph e).image=e '' closedBall (0:Ambient d) 1 := by
  rw [ofAmbientDiffeomorph,postcompose_image,round_image]

@[simp] theorem ofAmbientDiffeomorph_boundary_range
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    range (ofAmbientDiffeomorph e).boundaryMap=e '' sphere (0:Ambient d) 1 := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,(ofAmbientDiffeomorph_boundary_apply e x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,ofAmbientDiffeomorph_boundary_apply e ⟨x,hx⟩⟩

@[simp] theorem ofAmbientDiffeomorph_lowerPatch
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (ofAmbientDiffeomorph e).lowerPatch i=
      e '' {x : Ambient d | ‖x‖=1 ∧ x i≤0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,⟨mem_sphere_zero_iff_norm.mp x.property,hx⟩,
      (ofAmbientDiffeomorph_boundary_apply e x).symm⟩
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx⟩,hi,ofAmbientDiffeomorph_boundary_apply e _⟩

@[simp] theorem ofAmbientDiffeomorph_upperPatch
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (ofAmbientDiffeomorph e).upperPatch i=
      e '' {x : Ambient d | ‖x‖=1 ∧ 0≤x i} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,⟨mem_sphere_zero_iff_norm.mp x.property,hx⟩,
      (ofAmbientDiffeomorph_boundary_apply e x).symm⟩
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx⟩,hi,ofAmbientDiffeomorph_boundary_apply e _⟩

@[simp] theorem ofAmbientDiffeomorph_equator
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (i : Fin d) :
    (ofAmbientDiffeomorph e).equator i=
      e '' {x : Ambient d | ‖x‖=1 ∧ x i=0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,⟨mem_sphere_zero_iff_norm.mp x.property,hx⟩,
      (ofAmbientDiffeomorph_boundary_apply e x).symm⟩
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx⟩,hi,ofAmbientDiffeomorph_boundary_apply e _⟩
/-- The disk interior is the literal image of the open unit ball. -/
theorem ofAmbientDiffeomorph_interior_image
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    interior (ofAmbientDiffeomorph e).image=e '' ball (0:Ambient d) 1 := by
  rw [ofAmbientDiffeomorph_image]
  change interior (e.toHomeomorph '' closedBall (0:Ambient d) 1)=_
  rw [← e.toHomeomorph.image_interior,interior_closedBall]
  <;> norm_num

/-- The entire parametrized sphere is exactly the topological frontier. -/
theorem ofAmbientDiffeomorph_boundary_eq_frontier
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    range (ofAmbientDiffeomorph e).boundaryMap=frontier (ofAmbientDiffeomorph e).image := by
  rw [ofAmbientDiffeomorph_boundary_range,ofAmbientDiffeomorph_image]
  change _=frontier (e.toHomeomorph '' closedBall (0:Ambient d) 1)
  rw [← e.toHomeomorph.image_frontier,frontier_closedBall]
  <;> norm_num

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.postcompose,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_range,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_lowerPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_upperPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_equator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_eq_frontier] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
