import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleMovingSystem

/-!
# All-width inclusions for one synchronized moving system

The supplied ambient motions and all three Point families are kept unchanged.
At every nonnegative width up to the chosen radius, the actual labeled carrier
construction gives a jointly continuous closed embedding of each completed
native readout into the host completion, with the exact original occurrences.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

include ha haR in
private theorem movingSystemWidths_half_bound : a≤R/2 := by linarith
local notation "ha₂" => movingSystemWidths_half_bound ha haR
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha
local notation "YU" => F.SmoothedUpperReadoutSource i a ha L
local notation "YL" => F.SmoothedLowerReadoutSource i a ha L
local notation "IH" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "IU" => F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover
local notation "IL" => F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover
local notation "pH" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "pU" => F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin
local notation "pL" => F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin

variable (p q : ℝ→Ambient d≃ₘ[ℝ] Ambient d)
  (hp : ∀t x,x∉F.image→p t x=x) (hq : ∀t x,x∉F.image→q t x=x)
  (hps : ContDiff ℝ ∞ (fun z:ℝ×Ambient d=>p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z:ℝ×Ambient d=>q z.1 z.2))
local notation "gH" => F.regularCompatibleHostMotionImmersion i ha htame hΓ ha₂ hL hcover hmargin (b:=0) le_rfl p q hp hq hps hqs
local notation "gU" => F.movingUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover p
local notation "gL" => F.movingLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover q

variable (S : F.RegularCompatibleMovingSystem i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs)

/-- The radius projection with the native atlas instances installed. -/
abbrev movingSystemRadius : ℝ := by
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact S.radius

variable (w : ℝ) (hw : 0≤w)
  (hwR : w≤F.movingSystemRadius i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S)

/-- The actual completed native inclusion, through its labeled carrier and the host clamp. -/
def movingSystemUpperLiftAtWidth (t : unitInterval) :=
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin
    hw (p t.val) ((S.upper t).completedMap w) (S.upper_contained_width t w hw hwR)

theorem movingSystemUpperLiftAtWidth_isClosedEmbedding (t : unitInterval) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  IsClosedEmbedding (F.movingSystemUpperLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact F.movingUpperCompletedIntoHostCompletion_isClosedEmbedding i ha htame hΓ haR hL hcover hmargin
    hw (p t.val) ((S.upper t).completedMap w)
    (S.upper_contained_width t w hw hwR) (S.upper_embedded_width t w hw hwR).isEmbedding

theorem movingSystemUpperLiftAtWidth_physical (t : unitInterval) (z) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  (S.host t).completedMap w (F.movingSystemUpperLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t z) =
    (S.upper t).completedMap w z := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.movingUpperCompletedIntoHostCompletion_physical i ha htame hΓ haR hL hcover hmargin
    hw p q hp hq t.val ((S.upper t).completedMap w)
    (S.upper_contained_width t w hw hwR) (S.host t)
  intro y
  rw [S.host_f t]
  rfl

/-- The actual completed native inclusion, through its labeled carrier and the host clamp. -/
def movingSystemLowerLiftAtWidth (t : unitInterval) :=
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin
    hw (q t.val) ((S.lower t).completedMap w) (S.lower_contained_width t w hw hwR)

theorem movingSystemLowerLiftAtWidth_isClosedEmbedding (t : unitInterval) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  IsClosedEmbedding (F.movingSystemLowerLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact F.movingLowerCompletedIntoHostCompletion_isClosedEmbedding i ha htame hΓ haR hL hcover hmargin
    hw (q t.val) ((S.lower t).completedMap w)
    (S.lower_contained_width t w hw hwR) (S.lower_embedded_width t w hw hwR).isEmbedding

theorem movingSystemLowerLiftAtWidth_physical (t : unitInterval) (z) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  (S.host t).completedMap w (F.movingSystemLowerLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t z) =
    (S.lower t).completedMap w z := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.movingLowerCompletedIntoHostCompletion_physical i ha htame hΓ haR hL hcover hmargin
    hw p q hp hq t.val ((S.lower t).completedMap w)
    (S.lower_contained_width t w hw hwR) (S.host t)
  intro y
  rw [S.host_f t]
  rfl


/-- The full completed inclusion varies jointly continuously with time. -/
theorem continuous_movingSystemUpperLiftAtWidth_joint :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  Continuous (fun tz : unitInterval × Completion (IU).boundary w =>
    F.movingSystemUpperLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR tz.1 tz.2) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.continuous_movingUpperCompletedIntoHostCompletion_joint i ha htame hΓ haR hL hcover hmargin
    hw (fun t : unitInterval=>p t.val)
    (fun tz=>(S.upper tz.1).completedMap w tz.2) (fun t=>S.upper_contained_width t w hw hwR)
  · exact (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family p hps).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (Point.continuous_completedMap_joint hw).comp
      (S.continuous_upper.prodMap continuous_id)

/-- On original points the inclusion is the fixed native source occurrence,
not merely a point with the same physical image. -/
theorem movingSystemUpperLiftAtWidth_original (t : unitInterval) (x : YU) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  F.movingSystemUpperLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t
      (original (IU).boundary w x) =
    original (IH).boundary w
      (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover (b:=0) le_rfl x) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.movingUpperCompletedIntoHostCompletion_original i ha htame hΓ haR hL hcover hmargin
    hw (p t.val) ((S.upper t).completedMap w) (S.upper_contained_width t w hw hwR)
  rw [Point.completedMap_original,S.upper_f t]
  rfl

/-- The full completed inclusion varies jointly continuously with time. -/
theorem continuous_movingSystemLowerLiftAtWidth_joint :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  Continuous (fun tz : unitInterval × Completion (IL).boundary w =>
    F.movingSystemLowerLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR tz.1 tz.2) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.continuous_movingLowerCompletedIntoHostCompletion_joint i ha htame hΓ haR hL hcover hmargin
    hw (fun t : unitInterval=>q t.val)
    (fun tz=>(S.lower tz.1).completedMap w tz.2) (fun t=>S.lower_contained_width t w hw hwR)
  · exact (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family q hqs).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (Point.continuous_completedMap_joint hw).comp
      (S.continuous_lower.prodMap continuous_id)

/-- On original points the inclusion is the fixed native source occurrence,
not merely a point with the same physical image. -/
theorem movingSystemLowerLiftAtWidth_original (t : unitInterval) (x : YL) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  F.movingSystemLowerLiftAtWidth i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S w hw hwR t
      (original (IL).boundary w x) =
    original (IH).boundary w
      (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover (b:=0) le_rfl x) := by
  let : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  apply F.movingLowerCompletedIntoHostCompletion_original i ha htame hΓ haR hL hcover hmargin
    hw (q t.val) ((S.lower t).completedMap w) (S.lower_contained_width t w hw hwR)
  rw [Point.completedMap_original,S.lower_f t]
  rfl


open Lean Elab Command in
run_cmd do
  for decl in #[
    ``movingSystemRadius,
    ``movingSystemUpperLiftAtWidth,
    ``movingSystemLowerLiftAtWidth,
    ``movingSystemUpperLiftAtWidth_isClosedEmbedding,
    ``movingSystemLowerLiftAtWidth_isClosedEmbedding,
    ``movingSystemUpperLiftAtWidth_physical,
    ``movingSystemLowerLiftAtWidth_physical,
    ``continuous_movingSystemUpperLiftAtWidth_joint,
    ``continuous_movingSystemLowerLiftAtWidth_joint,
    ``movingSystemUpperLiftAtWidth_original,
    ``movingSystemLowerLiftAtWidth_original] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
