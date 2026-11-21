import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotion
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-!
# The native readouts move with the actual host motions

The two raw families use exactly the ambient diffeomorphisms in the host's
copywise descent. Their original source inclusions are fixed, retain the
native labels, and commute with the physical maps at every real time.
Uniform tameness on the closed time interval is derived from the original
readout collars; no unrelated rounding path is substituted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

private theorem movingReadout_piece_mem {S J : Set (Ambient d)}
    (hJ : J⊆thickening (3*a/8) S) (hb : 0≤b) {x : Ambient d}
    (hx : x∈closedBall F.outerBallCenter L\interior (QuarterNeighborhood.region S (2*a) (by positivity))) :
    x∈compatibleHostPiece (closedBall F.outerBallCenter (L+b)) J := by
  refine ⟨(closedBall_subset_closedBall (by linarith)) hx.1,?_⟩
  intro hi
  exact QuarterNeighborhood.exterior_avoids_inner_thickening (2*a) (by positivity) hx.2
    ((thickening_mono (by linarith : 3*a/8≤2*a/4-2*a/4096) S) (hJ (interior_subset hi)))

/- The definitions below use no choice of a collar or of a moving normal. -/
def originalUpperReadoutIntoRegularCompatibleHost (hb : 0≤b)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  DoubledCompactSource.left _ _ _ ⟨x.val,
    F.movingReadout_piece_mem ha (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha) hb
      (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).property⟩

def originalLowerReadoutIntoRegularCompatibleHost (hb : 0≤b)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  DoubledCompactSource.right _ _ _ ⟨x.val,
    F.movingReadout_piece_mem ha (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) hb
      (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).property⟩

@[simp] theorem originalUpperReadoutIntoRegularCompatibleHost_physical (hb : 0≤b)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x) = x.val := rfl

@[simp] theorem originalLowerReadoutIntoRegularCompatibleHost_physical (hb : 0≤b)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x) = x.val := rfl

theorem originalUpperReadoutIntoRegularCompatibleHost_height (hb : 0≤b)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    0≤(F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x).val.2 :=
  infDist_nonneg

theorem originalLowerReadoutIntoRegularCompatibleHost_height (hb : 0≤b)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x).val.2≤0 :=
  neg_nonpos.mpr infDist_nonneg

theorem originalUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding (hb : 0≤b) :
    IsClosedEmbedding (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb) := by
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply Continuous.isClosedEmbedding
    ((DoubledCompactSource.continuous_left _ _ _).comp (continuous_subtype_val.subtype_mk _))
  intro x y h
  exact Subtype.ext (congrArg (fun z => z.val.1) h)

theorem originalLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding (hb : 0≤b) :
    IsClosedEmbedding (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb) := by
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply Continuous.isClosedEmbedding
    ((DoubledCompactSource.continuous_right _ _ _).comp (continuous_subtype_val.subtype_mk _))
  intro x y h
  exact Subtype.ext (congrArg (fun z => z.val.1) h)

theorem contMDiff_originalUpperReadoutIntoRegularCompatibleHost
    (hmargin : a/256≤depth) (hb : 0≤b) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha (by linarith) hL hcover hmargin hb
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞
      (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.regularCompatibleHostAtlasData i htame hΓ ha (by linarith) hL hcover hmargin hb).contMDiff_of_physical
    (F.originalUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hb).continuous
    (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map.contMDiff

theorem contMDiff_originalLowerReadoutIntoRegularCompatibleHost
    (hmargin : a/256≤depth) (hb : 0≤b) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha (by linarith) hL hcover hmargin hb
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞
      (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.regularCompatibleHostAtlasData i htame hΓ ha (by linarith) hL hcover hmargin hb).contMDiff_of_physical
    (F.originalLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hb).continuous
    (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map.contMDiff

section Motion
variable (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x) (hq : ∀ t x, x∉F.image → q t x=x)
  (hps : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => q z.1 z.2))

include hp hq in
theorem originalUpperReadoutIntoRegularCompatibleHost_motion
    (hmargin : a/256≤depth) (hb : 0≤b) (t : ℝ)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q t
      (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x) =
        p t x.val := by
  apply DoubledCompactSource.descend_left
  exact DoubledCompactSource.separatedMotion_compatible
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (Set.disjoint_left.mpr (fun _ hx hy => F.regularCompatibleSharedRegion_subset_exterior i ha hx hy))
    (p t) (q t) (hp t) (hq t)

include hp hq in
theorem originalLowerReadoutIntoRegularCompatibleHost_motion
    (hmargin : a/256≤depth) (hb : 0≤b) (t : ℝ)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q t
      (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hb x) =
        q t x.val := by
  apply DoubledCompactSource.descend_right
  exact DoubledCompactSource.separatedMotion_compatible
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (Set.disjoint_left.mpr (fun _ hx hy => F.regularCompatibleSharedRegion_subset_exterior i ha hx hy))
    (p t) (q t) (hp t) (hq t)

def movingUpperReadoutImmersion (t : ℝ) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ImmersedRegion d (F.SmoothedUpperReadoutSource i a ha L)
      (F.SmoothedUpperReadoutBoundary i a ha L) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose (p t)

def movingLowerReadoutImmersion (t : ℝ) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ImmersedRegion d (F.SmoothedLowerReadoutSource i a ha L)
      (F.SmoothedLowerReadoutBoundary i a ha L) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose (q t)

@[simp] theorem movingUpperReadoutImmersion_map (t : ℝ)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p t).map x = p t x.val := rfl

@[simp] theorem movingLowerReadoutImmersion_map (t : ℝ)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q t).map x = q t x.val := rfl

include hp in
theorem movingUpperReadoutImmersion_fixed (t : ℝ)
    (x : F.SmoothedUpperReadoutSource i a ha L) (hx : x.val∉F.image) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p t).map x=x.val :=
  hp t x.val hx

include hq in
theorem movingLowerReadoutImmersion_fixed (t : ℝ)
    (x : F.SmoothedLowerReadoutSource i a ha L) (hx : x.val∉F.image) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q t).map x=x.val :=
  hq t x.val hx

theorem movingUpperReadoutImmersion_zero_map (hzero : ∀x, p 0 x=x)
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p 0).map x=x.val := hzero x.val

theorem movingLowerReadoutImmersion_zero_map (hzero : ∀x, q 0 x=x)
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q 0).map x=x.val := hzero x.val

@[simp] theorem movingUpperReadoutImmersion_boundary (t : ℝ) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p t).boundary =
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary := rfl

@[simp] theorem movingLowerReadoutImmersion_boundary (t : ℝ) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q t).boundary =
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary := rfl

theorem movingUpperReadoutImmersion_isClosedEmbedding (t : ℝ) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p t).map := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact ((p t).continuous.comp continuous_subtype_val).isClosedEmbedding
    ((p t).injective.comp Subtype.val_injective)

theorem movingLowerReadoutImmersion_isClosedEmbedding (t : ℝ) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q t).map := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact ((q t).continuous.comp continuous_subtype_val).isClosedEmbedding
    ((q t).injective.comp Subtype.val_injective)

include hps in
theorem contMDiff_movingUpperReadoutImmersion :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × F.SmoothedUpperReadoutSource i a ha L =>
        (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p z.1).map z.2) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).contMDiff_postcompose_family p hps

include hqs in
theorem contMDiff_movingLowerReadoutImmersion :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × F.SmoothedLowerReadoutSource i a ha L =>
        (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q z.1).map z.2) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).contMDiff_postcompose_family q hqs

include hps in
/-- The actual upper family has a continuous tame lift and one positive
width at which every full completed source is embedded. The radius and width
are obtained from compactness of the actual time interval. -/
theorem exists_movingUpperReadout_tame_family (hmargin : a/256≤depth) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    ∃ ε : ℝ, 0<ε ∧ ∃ P : unitInterval → TameParameterSpace.Point
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ε,
      Continuous P ∧
      (∀ t, (P t).f=F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p t.val) ∧
      ∃ δ : ℝ, 0<δ ∧ δ<ε ∧ ∀ t w, 0≤w → w≤δ → IsClosedEmbedding ((P t).completedMap w) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  obtain ⟨ε,hε,P,hP,hPf⟩ :=
    (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).collar.exists_uniform_tame_unitInterval
      (by positivity) (F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p)
      (fun _ => rfl) (F.contMDiff_movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p hps)
  refine ⟨ε,hε,P,hP,hPf,?_⟩
  apply TameParameterSpace.Point.exists_uniform_small_embedded_completion P hP hε
  intro t
  rw [hPf t]
  exact (F.movingUpperReadoutImmersion_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover p t.val).injective

include hqs in
/-- The same compact-time construction for the lower native family. -/
theorem exists_movingLowerReadout_tame_family (hmargin : a/256≤depth) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    ∃ ε : ℝ, 0<ε ∧ ∃ P : unitInterval → TameParameterSpace.Point
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ε,
      Continuous P ∧
      (∀ t, (P t).f=F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q t.val) ∧
      ∃ δ : ℝ, 0<δ ∧ δ<ε ∧ ∀ t w, 0≤w → w≤δ → IsClosedEmbedding ((P t).completedMap w) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  obtain ⟨ε,hε,P,hP,hPf⟩ :=
    (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).collar.exists_uniform_tame_unitInterval
      (by positivity) (F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q)
      (fun _ => rfl) (F.contMDiff_movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q hqs)
  refine ⟨ε,hε,P,hP,hPf,?_⟩
  apply TameParameterSpace.Point.exists_uniform_small_embedded_completion P hP hε
  intro t
  rw [hPf t]
  exact (F.movingLowerReadoutImmersion_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover q t.val).injective

end Motion

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``originalUpperReadoutIntoRegularCompatibleHost,
    ``originalLowerReadoutIntoRegularCompatibleHost,
    ``originalUpperReadoutIntoRegularCompatibleHost_physical,
    ``originalLowerReadoutIntoRegularCompatibleHost_physical,
    ``originalUpperReadoutIntoRegularCompatibleHost_height,
    ``originalLowerReadoutIntoRegularCompatibleHost_height,
    ``originalUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding,
    ``originalLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding,
    ``contMDiff_originalUpperReadoutIntoRegularCompatibleHost,
    ``contMDiff_originalLowerReadoutIntoRegularCompatibleHost,
    ``originalUpperReadoutIntoRegularCompatibleHost_motion,
    ``originalLowerReadoutIntoRegularCompatibleHost_motion,
    ``movingUpperReadoutImmersion,
    ``movingLowerReadoutImmersion,
    ``movingUpperReadoutImmersion_map,
    ``movingLowerReadoutImmersion_map,
    ``movingUpperReadoutImmersion_fixed,
    ``movingLowerReadoutImmersion_fixed,
    ``movingUpperReadoutImmersion_zero_map,
    ``movingLowerReadoutImmersion_zero_map,
    ``movingUpperReadoutImmersion_boundary,
    ``movingLowerReadoutImmersion_boundary,
    ``movingUpperReadoutImmersion_isClosedEmbedding,
    ``movingLowerReadoutImmersion_isClosedEmbedding,
    ``contMDiff_movingUpperReadoutImmersion,
    ``contMDiff_movingLowerReadoutImmersion,
    ``exists_movingUpperReadout_tame_family,
    ``exists_movingLowerReadout_tame_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
