import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedChannel
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryEmbeddedReference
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

local instance ringRefAdvance : Fact (0≤advance d) := ⟨Dpos⟩
local instance ringRefCompact : CompactSpace (HairpinJoin.proximal base marks tube b₀) := compact_left M.positive M.bound F M.rad (reflectedSystem H) (advance d) Dpos

/-- The actual two annular material components as points of the fixed parent. -/
def fixedRingPoint (u : RoundAnnulus.Source (d+2) ⊕ RoundAnnulus.Source (d+2)) : HairpinJoin.proximal base marks tube b₀ :=
  ⟨⟨pairOccurrence (ringOccurrence d) (1,u),Or.inl ⟨u,rfl⟩⟩,Or.inl (by
    change (F.pairHost hs M.K M.rad 1).f.map (pairOccurrence (ringOccurrence d) (1,u)) 0≤0
    rw [F.pair_ring_occurrence]
    linarith [F.ring_behind hs M.K M.rad M.templateBound u,M.positive])⟩

local notation "rings" => range (fixedRingPoint (H:=H) F)

theorem RealizedStage.ring_image : (embed).map '' rings=D.readouts.rings.visibleImage 1 := by
  rw [visibleImage_material,D.readouts.ring_occurrence]
  have eq (u : RoundAnnulus.Source (d+2)⊕RoundAnnulus.Source (d+2)) :
      (embed).map (fixedRingPoint (H:=H) F u)=original _ (8*1) (pairOccurrence (ringOccurrence d) (1,u)) := by
    obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj u
    apply congrArg (original _ (8*1))
    exact longOccurrence_ring (n:=m) M.positive M.bound F M.rad i x _ (by cases i <;> rfl)
  ext z
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,⟨u,rfl⟩,(eq u).symm⟩
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,⟨u,rfl⟩,eq u⟩

theorem RealizedStage.rings_embedded : InjOn (old).map ((embed).map '' rings) :=
  D.ring_image F ▸ D.readouts.rings.visibleImage_embedded 1

theorem RealizedStage.protected_ring_reference :
    protectedState M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d) (by norm_num : 0≤8*(1:ℝ)) tame rings D.visible=
    embeddedReference leftP g (FiniteEmbeddedSourceNaturality.source_injOn embed rings (D.rings_embedded F)) := by
  let rr := D.readouts.rings.visibleImage 1
  have eq : ((old).restriction (D.readouts.rings.large_visible 1)).mapState D.visible=
      embeddedReference old g (D.readouts.rings.visibleImage_embedded 1) :=
    D.annular.trans (reference_window old g _ isBounded_closedBall (D.readouts.rings.visibleImage_enclosed 1))
  have anySub (Y : Set _) (hy : Y⊆rr) (hv : Y⊆vis) :
      ((old).restriction hv).mapState D.visible=embeddedReference old g ((D.readouts.rings.visibleImage_embedded 1).mono hy) := by
    rw [←(old).restriction_trans hy (D.readouts.rings.large_visible 1),eq]
    exact reference_subset old g (D.readouts.rings.visibleImage_embedded 1) hy
  unfold protectedState
  rw [anySub ((embed).map '' rings) (D.ring_image F).subset]
  exact reference_embedded_parent leftP g old embed rings (D.rings_embedded F)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.protected_ring_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
