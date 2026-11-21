import ExtendibilityPaper.Geometry.SmoothDiskMovingReadoutClearance
import ExtendibilityPaper.Geometry.SmoothDiskReadoutManifolds
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! One common physical hole clearance for the whole actual completed
readout sources after the copywise ambient motions.  The normal fields are
the actual normals of the postcomposed immersions, not images of the old
normal vectors under a possibly nonlinear ambient map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

/-- Actual copywise postcomposition yields one positive width protecting
both whole completed sources, for every time in the compact parameter set.
The result includes every smaller nonnegative width and every genuine unit
normal, so later simultaneous collar-radius shrinking needs no new proof. -/
theorem exists_uniform_moving_completed_clearance
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    (upper lower : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hu : Continuous (fun z : P × Ambient d => upper z.1 z.2))
    (hl : Continuous (fun z : P × Ambient d => lower z.1 z.2)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    let fU := F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover
    let fL := F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈T, ∀ b : ℝ, 0≤b → b≤δ →
      (∀ ν : (fU.postcompose (upper p)).UnitNormal,
        Disjoint (range (WorkingCollar.extendedMap (fU.postcompose (upper p)) ν b))
          (upper p '' F.regularCompatibleUpperHole i (a/4) (by positivity))) ∧
      (∀ ν : (fL.postcompose (lower p)).UnitNormal,
        Disjoint (range (WorkingCollar.extendedMap (fL.postcompose (lower p)) ν b))
          (lower p '' F.regularCompatibleLowerHole i (a/4) (by positivity))) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  dsimp only
  obtain ⟨δ,hδ,hclear⟩ := F.exists_uniform_moving_readout_clearance i ha hT
    (fun p => upper p) (fun p => lower p) hu hl
    (fun p _ => (upper p).injective) (fun p _ => (lower p).injective)
  refine ⟨δ,hδ,?_⟩
  intro p hp b hb hbδ
  constructor
  · intro ν
    apply WorkingCollar.extendedMap_range_disjoint_of_cthickening _ ν hb
      (K := upper p '' F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity))
    · rw [ImmersedRegion.postcompose_range,F.smoothedUpperReadoutImmersion_range]
    · exact (hclear p hp).1.mono (cthickening_mono hbδ _) (self_subset_cthickening _)
  · intro ν
    apply WorkingCollar.extendedMap_range_disjoint_of_cthickening _ ν hb
      (K := lower p '' F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity))
    · rw [ImmersedRegion.postcompose_range,F.smoothedLowerReadoutImmersion_range]
    · exact (hclear p hp).2.mono (cthickening_mono hbδ _) (self_subset_cthickening _)

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``exists_uniform_moving_completed_clearance do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "exists_uniform_moving_completed_clearance depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
