import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarReferenceScale
import ExtendibilityPaper.Geometry.TameRelativeReferenceScale

/-! # Retaining the joint vacuum sector at a smaller geometric control radius

The working and data radii stay fixed. The narrower end collars read a
partial trace of the same joint marginal, on the same material sheets. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness GlobalSeed
universe u
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [T2Space M] {b : SmoothBoundary d M N} {R Q a r : ℝ} (p : Point b R) (hQ : 0<Q) (hQR : Q≤R)
local notation "q" => p.restrictScale hQ hQR

theorem restrictScale_halfCollar_subset (A : Set N) : halfCollar q A⊆halfCollar p A := by
  rintro _ ⟨⟨n,t⟩,⟨hn,depth⟩,rfl⟩
  refine ⟨(n,t),⟨hn,depth.trans_le (by linarith)⟩,?_⟩
  rw [←inwardHalf_of_half t]
  exact (p.restrictScale_collar_apply hQ hQR n t.property (depth.trans (half_lt_self hQ))).symm

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M]
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis) (ends : Bool → Set N)
  (ha : 0≤a) (haQ : a<Q) (hr : 0<r) (hrQ : r≤Q)
local notation "src" => workingSource H p a ha (haQ.trans_le hQR)
local notation "J" => (occurrence p a (ends false) ∪ occurrence p a (ends true))
local notation "K" => (occurrence q a (ends false) ∪ occurrence q a (ends true))
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "JV" => union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true))
local notation "vis" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)

/-- A global joint-sector witness supplies one at any smaller tame radius
that still contains the prescribed working collar and the tested balls. -/
theorem GlobalJointSectorNonempty.restrictScale
    (seed : GlobalJointSectorNonempty σ p ha (haQ.trans_le hQR) hr (hrQ.trans hQR) ends) :
    GlobalJointSectorNonempty σ q ha haQ hr hrQ ends := by
  obtain ⟨one,ρ,convex,density⟩ := seed
  have sub : K⊆J := union_subset_union (image_mono (restrictScale_halfCollar_subset p hQ hQR _))
    (image_mono (restrictScale_halfCollar_subset p hQ hQR _))
  refine ⟨one.mono sub,ρ,?_,?_⟩
  · let U := cthickening R (range (src).map)
    have hU : Bornology.IsBounded U := (isCompact_range (src).continuous_map).isBounded.cthickening
    have guard (z) : ball ((src).map z) R⊆U := fun y hy =>
      mem_cthickening_of_dist_le y ((src).map z) _ _ (mem_range_self _) (le_of_lt hy)
    have smaller (z) : ball ((src).map z) Q⊆U := (ball_subset_ball hQR).trans (guard z)
    change ρ∈informationConvexOn src (BallDataOn.ofGlobalState (U:=univ) σ) V W vis r hrQ
    rw [←informationConvexOn_window_eq_global src σ hU vis (fun z _ => smaller z) hr hrQ,
      buffered_convex_scale src hU _ hr hrQ hQR guard vis,
      informationConvexOn_window_eq_global src σ hU vis (fun z _ => guard z) hr (hrQ.trans hQR)]
    exact convex
  · have ref := congrArg (fromPhysical src one (source_bounded_image src J)).mapState density
    rw [fromPhysical_toPhysical] at ref
    have step := ((src).restriction_trans sub JV ρ).symm
    rw [ref] at step
    have eq := step.trans (HairpinSeedGeometry.reference_subset src σ one sub)
    exact (congrArg (toPhysical src (one.mono sub) (source_bounded_image src K)).mapState eq).trans
      (toPhysical_fromPhysical src (one.mono sub) _ _)

end ExtendibilityPaper.SectionNine.GeometricCollar
#print axioms ExtendibilityPaper.SectionNine.GeometricCollar.GlobalJointSectorNonempty.restrictScale
