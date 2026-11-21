import ExtendibilityPaper.Geometry.RoundBallTame

/-!
# Arbitrary smooth embedded closed disks

The source is the actual closed Euclidean unit ball with its proved
manifold-with-boundary structure. The data are only smoothness, injectivity,
and injectivity of the differential. Compactness supplies the topological
embedding. In particular no collar, reach, recovery, or image-boundary
identification is included among the fields.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable (d : ℕ) [NeZero d]

/-- A smooth embedding of the closed unit disk, including a nondegenerate
differential at its boundary. -/
structure SmoothDiskEmbedding where
  map : C^∞⟮𝓡∂ d, RoundBall.Source d; 𝓡 d, Ambient d⟯
  injective : Function.Injective map
  differential_injective : ∀ x,
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) map x)

namespace SmoothDiskEmbedding

variable {d} (F : SmoothDiskEmbedding d)

/-- Forget only global injectivity, retaining the canonical sphere boundary. -/
def toImmersedRegion : ImmersedRegion d (RoundBall.Source d) (RoundBall.Boundary d) where
  boundary := RoundBall.boundary d
  map := F.map
  differential_injective := F.differential_injective

@[simp] theorem toImmersedRegion_map : F.toImmersedRegion.map = F.map := rfl

@[simp] theorem toImmersedRegion_boundary :
    F.toImmersedRegion.boundary = RoundBall.boundary d := rfl

/-- The literal restriction of the disk map to the standard sphere. -/
def boundaryMap : C^∞⟮𝓡 (d - 1), RoundBall.Boundary d; 𝓡 d, Ambient d⟯ :=
  F.toImmersedRegion.boundaryMap

@[simp] theorem boundaryMap_apply (x : RoundBall.Boundary d) :
    F.boundaryMap x = F.map (RoundBall.boundaryInclusion d x) := rfl

/-- The compact physical disk, with no chosen interior data. -/
def image : Set (Ambient d) := range F.map

theorem isCompact_image : IsCompact F.image :=
  isCompact_range F.map.contMDiff.continuous

theorem isClosed_image : IsClosed F.image := F.isCompact_image.isClosed

theorem isClosedEmbedding_map : IsClosedEmbedding F.map :=
  F.map.contMDiff.continuous.isClosedEmbedding F.injective

theorem boundaryMap_injective : Function.Injective F.boundaryMap := by
  intro x y h
  have heq := F.injective h
  exact (RoundBall.boundaryInclusion_embedding d).injective heq

theorem isClosedEmbedding_boundaryMap : IsClosedEmbedding F.boundaryMap :=
  F.boundaryMap.contMDiff.continuous.isClosedEmbedding F.boundaryMap_injective

theorem isCompact_boundary : IsCompact (range F.boundaryMap) :=
  isCompact_range F.boundaryMap.contMDiff.continuous

theorem boundary_subset_image : range F.boundaryMap ⊆ F.image := by
  rintro _ ⟨x, rfl⟩
  exact ⟨RoundBall.boundaryInclusion d x, rfl⟩

theorem image_boundary_eq :
    F.map '' (𝓡∂ d).boundary (RoundBall.Source d) = range F.boundaryMap := by
  rw [← RoundBall.boundaryInclusion_range]
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨RoundBall.boundaryInclusion d n, ⟨n, rfl⟩, rfl⟩

/-- Round disks inhabit the same raw frontend as arbitrary smooth disks. -/
def round (center : Ambient d) (r : ℝ) (hr : 0 < r) : SmoothDiskEmbedding d where
  map := RoundBall.physicalMap d center r
  injective := RoundBall.physicalMap_injective d center r hr
  differential_injective := (RoundBall.immersion d center r hr).differential_injective

@[simp] theorem round_image (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    (round center r hr).image = Metric.closedBall center r :=
  RoundBall.physicalMap_range d center r hr

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.toImmersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosedEmbedding_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosedEmbedding_boundaryMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_boundary_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.round_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
