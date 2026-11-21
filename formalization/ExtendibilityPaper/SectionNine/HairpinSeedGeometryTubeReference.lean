import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedChannel
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterMarginals

/-! Exact global-state reference on every tube-side query of the fixed joined source. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin HairpinJoin SectionEight MovingAnnuli TameParameterSpace TameStateFamily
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
local notation "Z" => (old).regionSites vis \ (old).regionSites cut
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
local notation "store" => Register.storeFactors old Z D.disjoint
local notation "reg" => Register.region old joined route routePhys

local notation "phys" => physicalElongated (r:=M.rad) g M.positive.le (bendSites H M.positive M.rad_gt)
  (bendSites_behind M.positive M.rad_gt) m k
local notation "refRad" => MainScales.constants_reference_le_data one_pos M.macroScale
local notation "data₀" => BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=(4*M.W)*M.R) g

private theorem tube_route (i : (joined).Occurrence) (h : i.val.2∈range (Glued.right lft rgt)) :
    occ i=Register.physicalIndex old i.val.1 := by
  obtain ⟨y,hy⟩ := h
  exact Register.occurrence_physical old joined route routePhys i (hy ▸ JoinedRoute.right (b:=b₀) base marks tube injQ old embed y)

private theorem reference_on_embedded {E P : Type*} [MetricSpace E] [ProperSpace E] [TopologicalSpace P] [CompactSpace P]
    {A : AmbientSpinSystem E} (s : Source A P) (γ : GlobalState A.siteBasis) {V : Set P}
    (he : InjOn s.map V) (hb : Bornology.IsBounded (s.map '' V))
    {U : Set E} {R r : ℝ} (hr : r≤R) (q : ReferenceQuery s U V R r) :
    (s.restriction q.patch_subset).mapState ((FiniteEmbeddedWitness.fromPhysical s he hb).mapState
      (γ.state (A.regionSites (s.map '' V) hb)))=q.branch.reference (BallDataOn.ofGlobalState γ) hr q.data_admitted := by
  let ρ := (FiniteEmbeddedWitness.fromPhysical s he hb).mapState (γ.state (A.regionSites (s.map '' V) hb))
  have eq := FiniteEmbeddedWitness.branch_readout s he hb q.branch q.patch_subset ρ.val
  have hh : q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState ρ)=
      (A.restriction Metric.isBounded_ball hb (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset)).mapState
        ((FiniteEmbeddedWitness.toPhysical s he hb).mapState ρ) := QState.ext eq
  have e1 : (FiniteEmbeddedWitness.toPhysical s he hb).mapState ρ=γ.state _ := FiniteEmbeddedWitness.toPhysical_fromPhysical _ _ _ _
  rw [e1] at hh
  have e2 := γ.consistent (A.regionSites_mono Metric.isBounded_ball hb (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset))
  have e3 := γ.consistent (A.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball (Metric.ball_subset_ball hr : Metric.ball q.center r⊆Metric.ball q.center R))
  have herr := congrArg q.branch.fromPhysical.mapState (hh.trans (e2.trans e3.symm))
  exact (q.branch.fromPhysical_toPhysical _).symm.trans herr

/-- Every query lying in the tube is read from the elongated physical
density by the constructed distal channel and equals the global reference. -/
theorem RealizedStage.tube_query (V : Set (fixedWindow (H:=H) F)) (q : ReferenceQuery joined univ V ((4*M.W)*M.R) 1)
    (hy : q.branch.patch⊆range (Glued.right lft rgt)) :
    TubeReadout phys (((joined).restriction q.patch_subset).comp (D.joinedChannel F V))
      (q.branch.reference data₀ refRad q.data_admitted) := by
  refine ⟨_,D.joinedChannel_right F hy q.patch_subset,?_⟩
  simp only [QChannel.mapState_comp,rightPatch,D.shortened]
  let hb := ((isCompact_range (joined).continuous_map).isBounded.subset (image_subset_range (joined).map q.branch.patch))
  let W := q.branch.patch
  have hw (i : (joined).Occurrence) (hi : i∈(joined).regionSites W) :=
    tube_route D F i (hy (((joined).mem_regionSites _ _).mp hi))
  have h := Register.physical_patch old joined route routeInj routePhys Z D.disjoint g q.branch.map_injective_on_patch hb hw (D.right_register F hy)
  refine h.trans ?_
  let q' : ReferenceQuery joined univ W ((4*M.W)*M.R) 1 := ⟨q.center,q.branch,Subset.rfl,q.data_admitted⟩
  have hh := reference_on_embedded joined g q.branch.map_injective_on_patch hb refRad q'
  exact (restrictState_self _).symm.trans hh

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.tube_query do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
