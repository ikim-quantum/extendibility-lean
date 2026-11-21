import ExtendibilityPaper.SectionNine.HairpinSeedGeometryLeftReference
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRingReference
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTubeReference
/-! Concrete readouts of the fixed joined source from every positive-length material seed. -/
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

local instance fixedReadAdvance : Fact (0≤advance d) := ⟨Dpos⟩
local instance fixedReadCompact : CompactSpace (HairpinJoin.proximal base marks tube b₀) := compact_left M.positive M.bound F M.rad (reflectedSystem H) (advance d) Dpos
local notation "into" => fixedLeft (H:=H) F
local notation "rings" => range (fixedRingPoint (H:=H) F)

theorem fixedRing_embedded : InjOn (leftP).map rings := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
  have hinj := (F.pair_embedded hs M.K M.rad M.templateBound M.separated (a:=0) le_rfl M.epsilon_pos.le zero_le_one).2.1
  have eq : (F.pairRing hs M.K M.rad).f.map u=(F.pairRing hs M.K M.rad).f.map v := by
    rw [←F.pair_ring_occurrence hs M.K M.rad 1 u,←F.pair_ring_occurrence hs M.K M.rad 1 v]
    exact he
  have hu := hinj (by simpa only [Point.completedMap_original] using eq :
    (F.pairRing hs M.K M.rad).completedMap ((4*M.W)*0) (original _ _ u)=
      (F.pairRing hs M.K M.rad).completedMap ((4*M.W)*0) (original _ _ v))
  exact congrArg (fixedRingPoint (H:=H) F) (original_injective _ _ hu)

def joinedRings := (into).map '' rings
def joinedVacuum := ((into).toTarget rings).mapState (embeddedReference leftP g (fixedRing_embedded (H:=H) F))
def joinedAnchor := (exists_joint_anchor joined (joinedRings (H:=H) F) (joinedVacuum (H:=H) (g:=g) F)).choose

theorem joinedRings_embedded : InjOn (joined).map (joinedRings (H:=H) F) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  exact congrArg (into).map (fixedRing_embedded (H:=H) F hx hy h)

theorem joinedAnchor_annulus :
    ((joined).readout (joinedRings (H:=H) F)).mapState (joinedAnchor (H:=H) (g:=g) F)=
      embeddedReference joined g (joinedRings_embedded (H:=H) F) := by
  have e := congrArg ((into).toTarget rings).mapState
    (reference_embedded_parent leftP g joined into rings (joinedRings_embedded (H:=H) F))
  rw [(into).toTarget_fromTarget_state] at e
  exact (exists_joint_anchor joined (joinedRings (H:=H) F) (joinedVacuum (H:=H) (g:=g) F)).choose_spec.trans e.symm

local notation "seedZA" => (QChannel.traceRight _ _).mapState D.rawSeed

def RealizedStage.leftRead {Y : Set (fixedWindow (H:=H) F)} (hy : Y⊆range (Glued.left lft rgt)) :=
  ((QChannel.reindex (Register.coordinates old joined route routeInj routePhys Y).symm).comp
    (leftPatch store (outputCut D.proximal_subset) (D.left_register F hy))).mapState seedZA

theorem RealizedStage.parent_consistency {Y : Set (fixedWindow (H:=H) F)} (hy : Y⊆range (Glued.left lft rgt)) :
    IsConsistentOn joined data₀ Y 1 refRad (D.leftRead F hy) := by
  obtain ⟨A,rfl⟩ : ∃ A,(into).map '' A=Y := ⟨_,image_preimage_eq_of_subset hy⟩
  apply ((into).isConsistentOn_fromTarget_iff (fixedLeft_embedding (H:=H) F) data₀ A refRad _).mpr
  have eq := D.parent_reference F A
  change ((into).fromTarget A).mapState (D.leftRead F hy)=_ at eq
  rw [eq]
  exact D.fixed_consistent F A

theorem RealizedStage.protected_query (V : Set (fixedWindow (H:=H) F)) (q : ReferenceQuery joined univ V ((4*M.W)*M.R) 1)
    (hy : q.branch.patch⊆range (Glued.left lft rgt)) :
    ProtectedReadout D.rawSeed (((joined).restriction q.patch_subset).comp (D.joinedChannel F V))
      (q.branch.reference data₀ refRad q.data_admitted) := by
  refine ⟨_,D.joinedChannel_left F hy q.patch_subset,?_⟩
  let q' : ReferenceQuery joined univ q.branch.patch ((4*M.W)*M.R) 1 := ⟨q.center,q.branch,Subset.rfl,q.data_admitted⟩
  have h := (D.parent_consistency F hy) q'
  exact (restrictState_self (H:=(joined).localBasis) (D.leftRead F hy)).symm.trans h

theorem RealizedStage.leftRead_mono {A B : Set (fixedWindow (H:=H) F)} (hab : A⊆B) (hb : B⊆range (Glued.left lft rgt)) :
    ((joined).restriction hab).mapState (D.leftRead F hb)=D.leftRead F (hab.trans hb) :=
  Register.readout_mono old joined route routeInj routePhys (A:=(store).leftSites) hab (D.left_register F hb)
    ((QChannel.reindex (store).leftCoordinates'.symm).mapState ((capOperation (outputCut D.proximal_subset)).mapState seedZA))

theorem RealizedStage.ring_read {A : Set (fixedWindow (H:=H) F)} (ha : A⊆joinedRings (H:=H) F) :
    D.leftRead F (ha.trans (image_subset_range (into).map rings))=((joined).readout A).mapState (joinedAnchor (H:=H) (g:=g) F) := by
  let hy : joinedRings (H:=H) F⊆range (Glued.left lft rgt) := image_subset_range _ _
  have h := D.parent_reference F rings
  have e := congrArg ((into).toTarget rings).mapState (h.trans (D.protected_ring_reference F))
  rw [(into).toTarget_fromTarget_state] at e
  have hh : D.leftRead F hy=((joined).readout (joinedRings (H:=H) F)).mapState (joinedAnchor (H:=H) (g:=g) F) :=
    e.trans (exists_joint_anchor joined (joinedRings (H:=H) F) (joinedVacuum (H:=H) (g:=g) F)).choose_spec.symm
  exact (D.leftRead_mono F ha hy).symm.trans
    ((congrArg ((joined).restriction ha).mapState hh).trans ((joined).restriction_readout ha _))

theorem joinedAnchor_subannuli {A : Set (fixedWindow (H:=H) F)} (ha : A⊆joinedRings (H:=H) F) :
    ((joined).readout A).mapState (joinedAnchor (H:=H) (g:=g) F)=
      embeddedReference joined g ((joinedRings_embedded (H:=H) F).mono ha) := by
  rw [←(joined).restriction_readout ha,joinedAnchor_annulus]
  exact reference_subset joined g _ ha

def RealizedStage.fixed_readouts {A W V : Set (fixedWindow (H:=H) F)} (hV : W⊆V) (ha : A⊆joinedRings (H:=H) F) (hA : A⊆W) :
    HairpinReadouts joined data₀ hV refRad hA (joinedAnchor (H:=H) (g:=g) F) phys D.rawSeed where
  source_marginal := D.arm_marginal
  shorten := D.joinedChannel F V
  joint_annulus := ⟨_,D.joinedChannel_left F (ha.trans (image_subset_range (into).map rings)) (hA.trans hV),D.ring_read F ha⟩
  patches := by
    intro q
    obtain h|h := terminalJoined_patch_cover hs M.bound (lenpos n M.positive) F (reflectedSystem H) M.templateBound M.separated M.epsilon_pos.le Dpos
      one_pos (by linarith [M.wide]) univ V q
    · exact Or.inl (D.protected_query F V q h)
    · exact Or.inr (D.tube_query F V q h)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.fixed_readouts,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.joinedAnchor_subannuli] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
