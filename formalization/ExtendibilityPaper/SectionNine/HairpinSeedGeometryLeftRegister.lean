import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedChannel
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterProtected
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryGlobalConsistency

/-! The fixed proximal parent reads every transported material marginal in its original spin coordinates. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin HairpinJoin SectionEight MovingAnnuli TameParameterSpace TameStateFamily
open GeometricCircuitRecovery MarkovTensor DoubledReadoutRecovery
open TameSelectedQuantumChart WorkingCollar ImmersedConstraints FiniteSystem Retraction
universe u
variable {d n m k : ℕ} {M : PhysicalModel.{u} d} {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
variable {g : GlobalState H.siteBasis} {hk : k ≤ m} (D : RealizedStage M H g hk)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
private theorem mulpos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
private theorem lenpos (j : ℕ) {w : ℝ} (h : 0<w) : 0≤((j:ℝ)+2)*w := by positivity
local notation "hs" => mulpos M.positive
local notation "tame" => MainScales.constants_working_width_lt one_pos M.macroScale
local notation "base" => retainedSource hs M.bound (lenpos n M.positive) F (r:=M.rad) (reflectedSystem H)
local notation "marks" => retainedArms hs M.bound (lenpos n M.positive) F (r:=M.rad)
local notation "tube" => Retraction.finalTube d M.rad (4*M.W/4) (advance d)
local notation "a₀" => ((4*M.W)/16)
local notation "b₀" => (3*(4*M.W)/16)
local notation "leftP" => proximalSource base marks tube b₀
local notation "embed" => leftToLong M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d)
  (by all_goals norm_num : 0≤8*(1:ℝ)) tame
local notation "old" => workingSource (reflectedSystem H) (D.path.pairHost hs M.K M.rad 1) (8*1) (by all_goals norm_num) tame
local notation "cut" => retainedCut H M.positive M.bound D.path D.readouts k
local notation "vis" => visibleRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*(1:ℝ))
local notation "zRegs" => (old).regionSites vis \ (old).regionSites cut
local notation "injQ" => retained_injOn hs M.bound (lenpos n M.positive) F (reflectedSystem H) M.templateBound M.separated M.epsilon_pos.le
local notation "lft" => toProximal base marks tube a₀ b₀
local notation "rgt" => toDistal base marks tube a₀ b₀ injQ
local notation "Dpos" => (advance_bounds d).1.le

local notation "joined" => fixedSource (H:=H) F
local notation "route" => JoinedRoute.point (a:=a₀) base marks tube injQ old embed
local notation "routePhys" => JoinedRoute.point_physical (a:=a₀) base marks tube injQ old embed
local notation "routeInj" => JoinedRoute.point_injective base marks tube injQ (by linarith [M.positive] : 0<a₀)
  (by linarith [M.positive] : a₀≤b₀) old embed
local notation "occ" => Register.occurrence old joined route routePhys
local notation "store" => Register.storeFactors old zRegs D.disjoint
local notation "reg" => Register.region old joined route routePhys

local notation "phys" => physicalElongated (r:=M.rad) g M.positive.le (bendSites H M.positive M.rad_gt)
  (bendSites_behind M.positive M.rad_gt) m k
local notation "refRad" => MainScales.constants_reference_le_data one_pos M.macroScale
local notation "data₀" => BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=(4*M.W)*M.R) g

local notation "hcut" => (D.readouts.arms.visibleImage_embedded 1).mono (retainedCut_subset H M.positive M.bound D.path D.readouts (k:=k))
local notation "bcut" => isBounded_closedBall.subset ((image_mono (retainedCut_subset H M.positive M.bound D.path D.readouts (k:=k))).trans (D.readouts.arms.visibleImage_enclosed 1))
local notation "cutSites" => retainedCut_sites H M.positive M.bound D.path D.readouts hk
local notation "V₀" => (old).regionSites vis
local notation "kept" => CutFactors.kept old hcut bcut cutSites V₀ D.proximal_subset
local notation "seedFac" => Seed.factors H M.positive M.bound D.path D.readouts M.rad_gt hk
local notation "seedSupp" => Seed.support H M.positive M.bound D.path D.readouts M.rad_gt hk

def RealizedStage.rawSeed := TransportedSeed.truncate seedFac seedSupp D.visible

local instance : Fact (0≤advance d) := ⟨Dpos⟩
local instance : CompactSpace (HairpinJoin.proximal base marks tube b₀) := compact_left M.positive M.bound F M.rad (reflectedSystem H) (advance d) Dpos

def fixedLeft : SourceEmbedding leftP joined := ⟨Glued.left lft rgt,Glued.left_injective lft rgt,fun _ => rfl⟩
local notation "into" => fixedLeft (H:=H) F

theorem fixedLeft_embedding : IsEmbedding (into).map := by
  let : CompactSpace (retained hs M.bound (lenpos n M.positive) F M.rad) :=
    isCompact_iff_compactSpace.mp (retained_compact hs M.bound (lenpos n M.positive) F)
  let hQ := retainedArms_closed hs M.bound (lenpos n M.positive) F (r:=M.rad)
  let hT := finalTube_compact (d:=d) M.rad (4*M.W/4) (advance d) Dpos
  exact (Glued.closedEmbedding_left lft rgt (proximal_closedEmbedding base hQ hT).continuous
    (distal_closedEmbedding base hQ hT injQ)).isEmbedding

theorem seed_left_index (i : (leftP).Occurrence) :
    occ ((into).occurrenceMap i)=Register.keptIndex old cut ((embed).occurrenceMap i) := by
  by_cases h : JoinedRoute.marked base marks tube i.val.2
  · rw [Register.kept_inside old _ ((D.left_marked F i).mp h)]
    exact Register.occurrence_physical old joined route routePhys _ (JoinedRoute.left_marked (a:=a₀) base marks tube injQ old embed i.val.2 h)
  · rw [Register.kept_outside old _ (fun h' => h ((D.left_marked F i).mpr h'))]
    exact Register.occurrence_old old joined route routePhys _ _ (JoinedRoute.left_unmarked (a:=a₀) base marks tube injQ old embed i.val.2 h) rfl

theorem seed_parent_kept (Y : Set (HairpinJoin.proximal base marks tube b₀)) :
    (old).regionSites ((embed).map '' Y) ⊆ (kept).leftSites := by
  intro i hi
  let j := ((embed).occurrenceEquiv Y).symm ⟨i,hi⟩
  have e : (embed).occurrenceMap j.val=i := congrArg Subtype.val (((embed).occurrenceEquiv Y).apply_symm_apply ⟨i,hi⟩)
  rw [←e]
  obtain ⟨hm,hu⟩ := D.left_ownership F j.val
  by_cases h : JoinedRoute.marked base marks tube j.val.val.2
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hm h).2,(hm h).1⟩)
  · exact Finset.mem_union_right _ (hu h)

theorem seed_kept_visible : (kept).leftSites⊆V₀ := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact (old).regionSites_mono ((retainedCut_subset H M.positive M.bound D.path D.readouts).trans (D.readouts.arms.large_visible 1)) (Finset.mem_filter.mp h).1
  · exact (Finset.mem_sdiff.mp h).1

theorem seed_cap : (capOperation (Z:=Basis (old).localBasis zRegs) (outputCut (H:=H.siteBasis) D.proximal_subset)).mapState
    ((QChannel.traceRight _ _).mapState D.rawSeed)=
    (QChannel.reindex (kept).leftCoordinates').mapState (restrictState (H:=(old).localBasis) (seed_kept_visible D) D.visible) := by
  let bend := bendSites H M.positive M.rad_gt
  let behind := bendSites_behind (H:=H) M.positive M.rad_gt
  let B := linkSites H M.W M.rad m
  let coord := bareCoordinates (H:=H.siteBasis) (bend m) B (linkPrefix_disjoint M.positive.le bend behind m) k
  have sub (s : Finset H.Site) : ∀ q, prefixSites ∅ B q⊆prefixSites s B q := by
    intro q; induction q with
    | zero => exact Finset.empty_subset _
    | succ j ih => exact Finset.union_subset_union ih (Finset.Subset.refl _)
  have dis : Disjoint (prefixSites ∅ B k) (outputSites H M.W M.rad m k) :=
    ((physical_prefix_disjoint_host (r:=M.rad) M.positive.le (passes d M.W m) (bend m) (behind m) k).mono_right
      (sites_subset _ (place d (centerAt M.W m k) (elongatedPair d M.W (remaining M.W m k) M.rad)))).mono_left (sub _ _)
  exact CutFactors.capReference old hcut bcut cutSites dis coord V₀ D.proximal_subset
    ((old).regionSites_mono ((retainedCut_subset H M.positive M.bound D.path D.readouts).trans (D.readouts.arms.large_visible 1))) D.visible

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.seed_cap,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.seed_left_index] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
