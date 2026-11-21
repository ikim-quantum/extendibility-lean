import ExtendibilityPaper.SectionNine.HairpinSeedGeometryLeftRegister
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryParentRestriction
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterRead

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

local instance leftRefAdvance : Fact (0≤advance d) := ⟨Dpos⟩
local instance leftRefCompact : CompactSpace (HairpinJoin.proximal base marks tube b₀) := compact_left M.positive M.bound F M.rad (reflectedSystem H) (advance d) Dpos

local notation "into" => fixedLeft (H:=H) F

theorem RealizedStage.parent_reference (Y : Set (HairpinJoin.proximal base marks tube b₀)) :
    let P := (into).map '' Y
    let J := ((QChannel.reindex (Register.coordinates old joined route routeInj routePhys P).symm).comp
      (leftPatch store (outputCut D.proximal_subset) (D.left_register F (image_subset_range (into).map Y))))
    ((into).fromTarget Y).mapState (J.mapState ((QChannel.traceRight _ _).mapState D.rawSeed))=
      protectedState M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d) (by norm_num : 0≤8*(1:ℝ)) tame Y D.visible := by
  let h := seed_parent_kept D F Y
  let τ := restrictState (H:=(old).localBasis) (seed_kept_visible D) D.visible
  have e := Register.kept_channel old joined embed into Y route routeInj routePhys hcut bcut cutSites D.proximal_subset V₀ D.disjoint
    (seed_left_index D F) (D.left_register F (image_subset_range (into).map Y)) h
    (outputCut (H:=H.siteBasis) D.proximal_subset) ((QChannel.traceRight _ _).mapState D.rawSeed) τ (seed_cap D)
  exact e.trans (protectedState_through M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d)
    (by norm_num : 0≤8*(1:ℝ)) tame Y (seed_kept_visible D) h D.visible)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.parent_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
