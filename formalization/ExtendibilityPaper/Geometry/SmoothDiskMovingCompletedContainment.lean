import ExtendibilityPaper.Geometry.SmoothDiskMovingCompletedClearance

/-!
# Whole completed moving readouts in the enlarged native pieces

The flap motions fix the exterior of the original disk. Consequently they
and their inverses preserve every enclosing outer closed ball exactly.
The genuine unit normal formula bounds the entire completed physical
readout by the closed ball of radius `L+b`. Uniform moving-hole clearance
then puts its inverse ambient image in the actual native quarter-hole
piece. No proposed source inclusion or buffer certificate is assumed.

The radius is `L+b`, not `L`: the added outer shell is subsequently attached
to the original host by its existing radial completion map.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

namespace CompactMotion
variable {E : Type*}

/-- An actual bijection fixing the outside of a subset preserves every
larger containing set, without a boundary regularity hypothesis. -/
theorem mem_iff_of_fixed_outside (e : E ≃ E) {K S : Set E}
    (hfix : ∀ x∉K,e x=x) (hKS : K⊆S) (x : E) : e x∈S ↔ x∈S := by
  have houtside (x : E) (hx : x∉S) : e x=x :=
    hfix x (fun h => hx (hKS h))
  constructor
  · intro hx
    by_contra hn
    exact hn (houtside x hn ▸ hx)
  · intro hx
    by_contra hn
    have he : e x=x := e.injective (houtside (e x) hn)
    exact hn (he.symm ▸ hx)

end CompactMotion

namespace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Actual normal extension enlarges an enclosing physical ball by at
most the literal collar width, including both closed endpoints. -/
theorem extendedMap_range_subset_enlarged_closedBall
    (f : ImmersedRegion d M N) (ν : f.UnitNormal)
    {c : Ambient d} {L b : ℝ} (hL : 0≤L) (hb : 0≤b)
    (hrange : range f.map⊆closedBall c L) :
    range (extendedMap f ν b)⊆closedBall c (L+b) := by
  have h := (extendedMap_range_subset_cthickening f ν hb).trans
    (cthickening_subset_of_subset b hrange)
  simpa only [cthickening_closedBall hb hL,add_comm b L] using h

end WorkingCollar

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

include ha hdepth hcover in
private theorem image_subset_moving_outer_ball :
    F.image⊆closedBall F.outerBallCenter L :=
  (self_subset_thickening (by positivity : 0<2*a) _).trans
    (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))

/-- The literal inverse ambient coordinate of every completed moving
readout belongs to its enlarged native host piece, uniformly in time.
The same width works for the two independent native motions. -/
theorem exists_uniform_moving_completed_containment
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    (upper lower : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hu : Continuous (fun z : P × Ambient d => upper z.1 z.2))
    (hl : Continuous (fun z : P × Ambient d => lower z.1 z.2))
    (hufix : ∀ p∈T, ∀ x∉F.image, upper p x=x)
    (hlfix : ∀ p∈T, ∀ x∉F.image, lower p x=x) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    let fU := F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover
    let fL := F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈T, ∀ b : ℝ, 0≤b → b≤δ →
      (∀ ν : (fU.postcompose (upper p)).UnitNormal,
        ∀ z : WorkingCollar.Completion fU.boundary b,
        (upper p).symm (WorkingCollar.extendedMap (fU.postcompose (upper p)) ν b z) ∈
          compatibleHostPiece (closedBall F.outerBallCenter (L+b))
            (F.regularCompatibleUpperHole i (a/4) (by positivity))) ∧
      (∀ ν : (fL.postcompose (lower p)).UnitNormal,
        ∀ z : WorkingCollar.Completion fL.boundary b,
        (lower p).symm (WorkingCollar.extendedMap (fL.postcompose (lower p)) ν b z) ∈
          compatibleHostPiece (closedBall F.outerBallCenter (L+b))
            (F.regularCompatibleLowerHole i (a/4) (by positivity))) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  dsimp only
  obtain ⟨δ,hδ,hclear⟩ := F.exists_uniform_moving_completed_clearance i
    htame hΓ ha haR hL hdepth hcover hT upper lower hu hl
  have hFB := F.image_subset_moving_outer_ball ha hdepth hcover
  refine ⟨δ,hδ,?_⟩
  intro p hp b hb hbδ
  have hFBb : F.image⊆closedBall F.outerBallCenter (L+b) :=
    hFB.trans (closedBall_subset_closedBall (by linarith))
  constructor
  · intro ν z
    let f := (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose (upper p)
    have hmem : WorkingCollar.extendedMap f ν b z∈closedBall F.outerBallCenter (L+b) := by
      apply WorkingCollar.extendedMap_range_subset_enlarged_closedBall f ν hL.le hb _ ⟨z,rfl⟩
      rw [ImmersedRegion.postcompose_range,F.smoothedUpperReadoutImmersion_range]
      rintro _ ⟨x,hx,rfl⟩
      exact (CompactMotion.mem_iff_of_fixed_outside (upper p).toEquiv (hufix p hp) hFB x).mpr hx.1
    refine ⟨?_,?_⟩
    · apply (CompactMotion.mem_iff_of_fixed_outside (upper p).toEquiv
        (hufix p hp) hFBb _).mp
      simpa using hmem
    · intro hi
      apply disjoint_left.mp ((hclear p hp b hb hbδ).1 ν) ⟨z,rfl⟩
      exact ⟨_,interior_subset hi,Diffeomorph.apply_symm_apply _ _⟩
  · intro ν z
    let f := (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose (lower p)
    have hmem : WorkingCollar.extendedMap f ν b z∈closedBall F.outerBallCenter (L+b) := by
      apply WorkingCollar.extendedMap_range_subset_enlarged_closedBall f ν hL.le hb _ ⟨z,rfl⟩
      rw [ImmersedRegion.postcompose_range,F.smoothedLowerReadoutImmersion_range]
      rintro _ ⟨x,hx,rfl⟩
      exact (CompactMotion.mem_iff_of_fixed_outside (lower p).toEquiv (hlfix p hp) hFB x).mpr hx.1
    refine ⟨?_,?_⟩
    · apply (CompactMotion.mem_iff_of_fixed_outside (lower p).toEquiv
        (hlfix p hp) hFBb _).mp
      simpa using hmem
    · intro hi
      apply disjoint_left.mp ((hclear p hp b hb hbδ).2 ν) ⟨z,rfl⟩
      exact ⟨_,interior_subset hi,Diffeomorph.apply_symm_apply _ _⟩

end SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``CompactMotion.mem_iff_of_fixed_outside,
      ``WorkingCollar.extendedMap_range_subset_enlarged_closedBall,
      ``SmoothDiskEmbedding.exists_uniform_moving_completed_containment] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
