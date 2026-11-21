import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleMovingReadouts
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotionTameFamily
import ExtendibilityPaper.Geometry.SmoothDiskMovingCompletedEmbeddings
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-!
# A synchronized host and its two actual moving readouts

The ambient motions are supplied once. Compact-time tameness, small embedded
completions, and native carrier clearance are all derived before choosing the
common scale. The construction retains the exact original source labels.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry
open TameParameterSpace WorkingCollar
section Synchronized
variable {d : ℕ} [NeZero d]
variable {MH MU ML : Type*} [TopologicalSpace MH] [TopologicalSpace MU] [TopologicalSpace ML]
variable {NH NU NL : Type*} [TopologicalSpace NH] [TopologicalSpace NU] [TopologicalSpace NL]
variable [ChartedSpace (EuclideanHalfSpace d) MH] [ChartedSpace (EuclideanHalfSpace d) MU]
  [ChartedSpace (EuclideanHalfSpace d) ML]
variable [ChartedSpace (Ambient (d-1)) NH] [ChartedSpace (Ambient (d-1)) NU]
  [ChartedSpace (Ambient (d-1)) NL]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡∂ d) ∞ MU] [IsManifold (𝓡∂ d) ∞ ML]
variable [IsManifold (𝓡 (d-1)) ∞ NH] [IsManifold (𝓡 (d-1)) ∞ NU] [IsManifold (𝓡 (d-1)) ∞ NL]
variable {bH : SmoothBoundary d MH NH} {bU : SmoothBoundary d MU NU} {bL : SmoothBoundary d ML NL}
variable {rH rY : ℝ}

/-- A produced synchronized family, with concrete carrier membership and
all compact-time geometric conclusions stored together. -/
structure SynchronizedNativeMotion
    (baseH : Point bH rH) (baseU : Point bU rY) (baseL : Point bL rY)
    (gH : ℝ→ImmersedRegion d MH NH) (gU : ℝ→ImmersedRegion d MU NU)
    (gL : ℝ→ImmersedRegion d ML NL)
    (p q : ℝ→Ambient d≃ₘ[ℝ] Ambient d)
    (carrierU carrierL : ℝ→Set (Ambient d)) (fixedRegion : Set MH) where
  radius : ℝ
  positive : 0<radius
  le_host : radius≤rH
  le_readout : radius≤rY
  host : unitInterval→Point bH radius
  upper : unitInterval→Point bU radius
  lower : unitInterval→Point bL radius
  continuous_host : Continuous host
  continuous_upper : Continuous upper
  continuous_lower : Continuous lower
  host_f : ∀t,(host t).f=gH t.val
  upper_f : ∀t,(upper t).f=gU t.val
  lower_f : ∀t,(lower t).f=gL t.val
  host_zero : host 0=baseH.restrictScale positive le_host
  upper_zero : upper 0=baseU.restrictScale positive le_readout
  lower_zero : lower 0=baseL.restrictScale positive le_readout
  terminal_embedded : IsClosedEmbedding ((host 1).completedMap (radius/2))
  upper_embedded : ∀t,IsClosedEmbedding ((upper t).completedMap (radius/2))
  lower_embedded : ∀t,IsClosedEmbedding ((lower t).completedMap (radius/2))
  upper_contained : ∀t z,(p t.val).symm ((upper t).completedMap (radius/2) z)∈carrierU (radius/2)
  lower_contained : ∀t z,(q t.val).symm ((lower t).completedMap (radius/2) z)∈carrierL (radius/2)
  host_fixed : ∀t,EqOn (host t).f.map baseH.f.map fixedRegion
  upper_embedded_width : ∀t w,0≤w→w≤radius→IsClosedEmbedding ((upper t).completedMap w)
  lower_embedded_width : ∀t w,0≤w→w≤radius→IsClosedEmbedding ((lower t).completedMap w)
  upper_contained_width : ∀t w,0≤w→w≤radius→∀z,(p t.val).symm ((upper t).completedMap w z)∈carrierU w
  lower_contained_width : ∀t w,0≤w→w≤radius→∀z,(q t.val).symm ((lower t).completedMap w z)∈carrierL w
end Synchronized
end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

include ha haR in
private theorem movingSystem_half_bound : a≤R/2 := by linarith
local notation "ha₂" => movingSystem_half_bound ha haR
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

/-- The concrete specialization retains the existing three native atlases. -/
abbrev RegularCompatibleMovingSystem : Type := by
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
  exact SynchronizedNativeMotion (pH) (pU) (pL) gH gU gL p q
    (fun w=>compatibleHostPiece (closedBall F.outerBallCenter (L+w))
      (F.regularCompatibleUpperHole i (a/4) (by positivity)))
    (fun w=>compatibleHostPiece (closedBall F.outerBallCenter (L+w))
      (F.regularCompatibleLowerHole i (a/4) (by positivity)))
    (F.regularCompatibleHostReference i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).collar.region

/-- The system is constructed from the supplied motions, rather than from
independently chosen deformation paths or assumed completion inclusions. -/
theorem exists_regularCompatibleMovingSystem_le
    (hzero : ∀x,p 0 x=x ∧ q 0 x=x)
    (hend : IsClosedEmbedding (F.regularCompatibleHostMotion i ha
      (closedBall F.outerBallCenter (L+0)) p q 1))
    (cap : ℝ) (hcap : 0<cap) :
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
    ∃ S : F.RegularCompatibleMovingSystem i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs,
      S.radius≤cap := by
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
  obtain ⟨rU,hrU,U,hU,hUf,wU,hwU,_,hUemb⟩ :=
    F.exists_movingUpperReadout_tame_family i htame hΓ ha haR hL hdepth hcover p hps hmargin
  obtain ⟨rL,hrL,V,hV,hVf,wL,hwL,_,hVemb⟩ :=
    F.exists_movingLowerReadout_tame_family i htame hΓ ha haR hL hdepth hcover q hqs hmargin
  obtain ⟨δ,hδ,hcontains⟩ := F.exists_uniform_moving_completed_containment i htame hΓ ha haR hL hdepth hcover
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)) p q hps.continuous hqs.continuous
    (fun t _=>hp t) (fun t _=>hq t)
  let η := min rU (min rL (min wU (min wL (min δ (a/512)))))
  have hη : 0<η := lt_min hrU (lt_min hrL (lt_min hwU (lt_min hwL (lt_min hδ (by positivity)))))
  obtain ⟨ε,hε,hεH,hεmin,W,hW,hWf,hWzero,hWemb,hWcomplete,hWfix⟩ :=
    F.exists_regularCompatibleHostMotionTameFamily i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
      p q hp hq hps hqs hzero hend (min η cap) (lt_min hη hcap)
  have hεη : ε≤η := hεmin.trans (min_le_left _ _)
  have hεcap : ε≤cap := hεmin.trans (min_le_right _ _)
  have hεU : ε≤rU := hεη.trans (min_le_left _ _)
  have hεV : ε≤rL := hεη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεwU : ε≤wU := hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεwL : ε≤wL := hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hεδ : ε≤δ := hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hεa : ε≤a/512 := hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  let U' : unitInterval→Point (IU).boundary ε := fun t=>(U t).restrictScale hε hεU
  let V' : unitInterval→Point (IL).boundary ε := fun t=>(V t).restrictScale hε hεV
  have hU'f (t) : (U' t).f=gU t.val := hUf t
  have hV'f (t) : (V' t).f=gL t.val := hVf t
  refine ⟨⟨ε,hε,hεH,hεa,W,U',V',hW,
    (Point.continuous_restrictScale hε hεU).comp hU,
    (Point.continuous_restrictScale hε hεV).comp hV,
    hWf,hU'f,hV'f,hWzero,?_,?_,hWcomplete,?_,?_,?_,?_,hWfix,?_,?_,?_,?_⟩,hεcap⟩
  · apply Point.eq_of_map_eq
    intro x
    change (U' 0).f.map x=x.val
    rw [hU'f 0]
    exact (hzero x.val).1
  · apply Point.eq_of_map_eq
    intro x
    change (V' 0).f.map x=x.val
    rw [hV'f 0]
    exact (hzero x.val).2
  · intro t
    exact hUemb t (ε/2) (half_pos hε).le ((half_le_self hε.le).trans hεwU)
  · intro t
    exact hVemb t (ε/2) (half_pos hε).le ((half_le_self hε.le).trans hεwL)
  · intro t
    have hmem := (hcontains t.val t.property (ε/2) (half_pos hε).le
      ((half_le_self hε.le).trans hεδ)).1
    generalize hu : U' t=v at *
    rcases v with ⟨f,hb,ν,hpos,hcurv,hcollar⟩
    have hf := hU'f t
    rw [hu] at hf
    change f=gU t.val at hf
    subst f
    exact hmem ν
  · intro t
    have hmem := (hcontains t.val t.property (ε/2) (half_pos hε).le
      ((half_le_self hε.le).trans hεδ)).2
    generalize hv : V' t=v at *
    rcases v with ⟨f,hb,ν,hpos,hcurv,hcollar⟩
    have hf := hV'f t
    rw [hv] at hf
    change f=gL t.val at hf
    subst f
    exact hmem ν

  · intro t w hw hwε
    exact hUemb t w hw (hwε.trans hεwU)
  · intro t w hw hwε
    exact hVemb t w hw (hwε.trans hεwL)
  · intro t w hw hwε
    have hmem := (hcontains t.val t.property w hw (hwε.trans hεδ)).1
    generalize hu : U' t=v at *
    rcases v with ⟨f,hb,ν,hpos,hcurv,hcollar⟩
    have hf := hU'f t
    rw [hu] at hf
    change f=gU t.val at hf
    subst f
    exact hmem ν
  · intro t w hw hwε
    have hmem := (hcontains t.val t.property w hw (hwε.trans hεδ)).2
    generalize hv : V' t=v at *
    rcases v with ⟨f,hb,ν,hpos,hcurv,hcollar⟩
    have hf := hV'f t
    rw [hv] at hf
    change f=gL t.val at hf
    subst f
    exact hmem ν

/-- The uncapped convenience form preserves the original interface. -/
theorem exists_regularCompatibleMovingSystem
    (hzero : ∀x,p 0 x=x ∧ q 0 x=x)
    (hend : IsClosedEmbedding (F.regularCompatibleHostMotion i ha
      (closedBall F.outerBallCenter (L+0)) p q 1)) :
    Nonempty (F.RegularCompatibleMovingSystem i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs) := by
  obtain ⟨S,_⟩ := F.exists_regularCompatibleMovingSystem_le i htame hΓ ha haR hL hdepth hcover hmargin
    p q hp hq hps hqs hzero hend 1 zero_lt_one
  exact ⟨S⟩

variable (S : F.RegularCompatibleMovingSystem i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs)

/-- The actual completed native inclusion, through its labeled carrier and the host clamp. -/
def movingSystemUpperLift (t : unitInterval) :=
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
    (half_pos S.positive).le (p t.val) ((S.upper t).completedMap (S.radius/2)) (S.upper_contained t)

theorem movingSystemUpperLift_isClosedEmbedding (t : unitInterval) :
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
  IsClosedEmbedding (F.movingSystemUpperLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t) := by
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
    (half_pos S.positive).le (p t.val) ((S.upper t).completedMap (S.radius/2))
    (S.upper_contained t) (S.upper_embedded t).isEmbedding

theorem movingSystemUpperLift_physical (t : unitInterval) (z) :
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
  (S.host t).completedMap (S.radius/2) (F.movingSystemUpperLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t z) =
    (S.upper t).completedMap (S.radius/2) z := by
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
    (half_pos S.positive).le p q hp hq t.val ((S.upper t).completedMap (S.radius/2))
    (S.upper_contained t) (S.host t)
  intro y
  rw [S.host_f t]
  rfl

/-- The actual completed native inclusion, through its labeled carrier and the host clamp. -/
def movingSystemLowerLift (t : unitInterval) :=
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
    (half_pos S.positive).le (q t.val) ((S.lower t).completedMap (S.radius/2)) (S.lower_contained t)

theorem movingSystemLowerLift_isClosedEmbedding (t : unitInterval) :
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
  IsClosedEmbedding (F.movingSystemLowerLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t) := by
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
    (half_pos S.positive).le (q t.val) ((S.lower t).completedMap (S.radius/2))
    (S.lower_contained t) (S.lower_embedded t).isEmbedding

theorem movingSystemLowerLift_physical (t : unitInterval) (z) :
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
  (S.host t).completedMap (S.radius/2) (F.movingSystemLowerLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t z) =
    (S.lower t).completedMap (S.radius/2) z := by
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
    (half_pos S.positive).le p q hp hq t.val ((S.lower t).completedMap (S.radius/2))
    (S.lower_contained t) (S.host t)
  intro y
  rw [S.host_f t]
  rfl


/-- The full completed inclusion varies jointly continuously with time. -/
theorem continuous_movingSystemUpperLift_joint :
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
  Continuous (fun tz : unitInterval × Completion (IU).boundary (S.radius/2) =>
    F.movingSystemUpperLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S tz.1 tz.2) := by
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
    (half_pos S.positive).le (fun t : unitInterval=>p t.val)
    (fun tz=>(S.upper tz.1).completedMap (S.radius/2) tz.2) S.upper_contained
  · exact (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family p hps).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (Point.continuous_completedMap_joint (half_pos S.positive).le).comp
      (S.continuous_upper.prodMap continuous_id)

/-- On original points the inclusion is the fixed native source occurrence,
not merely a point with the same physical image. -/
theorem movingSystemUpperLift_original (t : unitInterval) (x : YU) :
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
  F.movingSystemUpperLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t
      (original (IU).boundary (S.radius/2) x) =
    original (IH).boundary (S.radius/2)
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
    (half_pos S.positive).le (p t.val) ((S.upper t).completedMap (S.radius/2)) (S.upper_contained t)
  rw [Point.completedMap_original,S.upper_f t]
  rfl

/-- The full completed inclusion varies jointly continuously with time. -/
theorem continuous_movingSystemLowerLift_joint :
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
  Continuous (fun tz : unitInterval × Completion (IL).boundary (S.radius/2) =>
    F.movingSystemLowerLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S tz.1 tz.2) := by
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
    (half_pos S.positive).le (fun t : unitInterval=>q t.val)
    (fun tz=>(S.lower tz.1).completedMap (S.radius/2) tz.2) S.lower_contained
  · exact (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family q hqs).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (Point.continuous_completedMap_joint (half_pos S.positive).le).comp
      (S.continuous_lower.prodMap continuous_id)

/-- On original points the inclusion is the fixed native source occurrence,
not merely a point with the same physical image. -/
theorem movingSystemLowerLift_original (t : unitInterval) (x : YL) :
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
  F.movingSystemLowerLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t
      (original (IL).boundary (S.radius/2) x) =
    original (IH).boundary (S.radius/2)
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
    (half_pos S.positive).le (q t.val) ((S.lower t).completedMap (S.radius/2)) (S.lower_contained t)
  rw [Point.completedMap_original,S.lower_f t]
  rfl


open Lean Elab Command in
run_cmd do
  for decl in #[
    ``RegularCompatibleMovingSystem,
    ``exists_regularCompatibleMovingSystem,
    ``exists_regularCompatibleMovingSystem_le,
    ``movingSystemUpperLift,
    ``movingSystemLowerLift,
    ``movingSystemUpperLift_isClosedEmbedding,
    ``movingSystemLowerLift_isClosedEmbedding,
    ``movingSystemUpperLift_physical,
    ``movingSystemLowerLift_physical,
    ``continuous_movingSystemUpperLift_joint,
    ``continuous_movingSystemLowerLift_joint,
    ``movingSystemUpperLift_original,
    ``movingSystemLowerLift_original] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
