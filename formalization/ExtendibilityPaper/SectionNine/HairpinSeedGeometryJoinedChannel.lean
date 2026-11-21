import ExtendibilityPaper.SectionNine.HairpinSeedGeometryOwnership
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterChannel

/-! A single channel on the fixed quotient window, including the actual
overlap. Its proximal and tube restrictions factor through the unchanged
cap and the distal arm-and-bend registers, respectively. -/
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

abbrev fixedWindow := @Glued _ _ _ lft rgt
abbrev fixedSource := terminalJoinedSource (c:=advance d) hs M.bound (lenpos n M.positive) F (reflectedSystem H)
  M.templateBound M.separated M.epsilon_pos.le Dpos
instance : CompactSpace (fixedWindow (H:=H) F) := terminalJoined_compact hs M.bound (lenpos n M.positive) F
  (reflectedSystem H) M.templateBound M.separated M.epsilon_pos.le Dpos

local notation "joined" => fixedSource (H:=H) F
local notation "route" => JoinedRoute.point (a:=a₀) base marks tube injQ old embed
local notation "routePhys" => JoinedRoute.point_physical (a:=a₀) base marks tube injQ old embed
local notation "routeInj" => JoinedRoute.point_injective base marks tube injQ (by linarith [M.positive] : 0<a₀)
  (by linarith [M.positive] : a₀≤b₀) old embed
local notation "occ" => Register.occurrence old joined route routePhys
local notation "store" => Register.storeFactors old Z D.disjoint
local notation "reg" => Register.region old joined route routePhys

private theorem leftSpin (i : (joined).Occurrence) (h : i.val.2∈range (Glued.left lft rgt)) :
    occ i∈(store).leftSites := by
  obtain ⟨x,hx⟩ := h
  let j : (leftP).Occurrence := ⟨(i.val.1,x),by
    change (joined).map (Glued.left lft rgt x)=_
    rw [hx]; exact i.property⟩
  obtain ⟨leftMark,unmark⟩ := D.left_ownership F j
  by_cases hm : JoinedRoute.marked base marks tube x
  · have e := (JoinedRoute.left_marked (a:=a₀) base marks tube injQ old embed x hm)
    have hv := Register.occurrence_physical old joined route routePhys i (hx ▸ e)
    exact hv ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j.val.1,(leftMark hm).1,rfl⟩)
  · have e := JoinedRoute.left_unmarked (a:=a₀) base marks tube injQ old embed x hm
    have hv := Register.occurrence_old old joined route routePhys i ((embed).occurrenceMap j) (hx ▸ e) rfl
    exact hv ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,unmark hm,rfl⟩)

private theorem rightSpin (i : (joined).Occurrence) (h : i.val.2∈range (Glued.right lft rgt)) :
    occ i∈(store).rightSites := by
  obtain ⟨y,hy⟩ := h
  have e := JoinedRoute.right (b:=b₀) base marks tube injQ old embed y
  have hv := Register.occurrence_physical old joined route routePhys i (hy ▸ e)
  have hp : y.val= -H.position i.val.1 := by
    change (joined).map (Glued.right lft rgt y)=_
    rw [hy]; exact i.property
  have ht : -H.position i.val.1∈Retraction.finalTube d M.rad M.W (advance d) := by
    have hh : y.val∈tube := y.property.1
    have eq : tube=Retraction.finalTube d M.rad M.W (advance d) := congrArg (fun w => Retraction.finalTube d M.rad w (advance d)) (by ring)
    exact hp ▸ eq ▸ hh
  rw [hv]
  by_cases hlo : (-H.position i.val.1) 0≤5*M.W/4
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,(D.proximal_def _).mpr ⟨ht,hlo⟩,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,(D.distal_def _).mpr ⟨ht,lt_of_not_ge hlo⟩,rfl⟩)

theorem RealizedStage.left_register {Y : Set (fixedWindow (H:=H) F)} (hy : Y⊆range (Glued.left lft rgt)) :
    reg Y⊆(store).leftSites := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact leftSpin D F j (hy (((joined).mem_regionSites _ _).mp hj))

theorem RealizedStage.right_register {Y : Set (fixedWindow (H:=H) F)} (hy : Y⊆range (Glued.right lft rgt)) :
    reg Y⊆(store).rightSites := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact rightSpin D F j (hy (((joined).mem_regionSites _ _).mp hj))

theorem RealizedStage.window_register (V : Set (fixedWindow (H:=H) F)) : reg V⊆(store).support := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  have h : j.val.2∈range (Glued.left lft rgt) ∪ range (Glued.right lft rgt) := by rw [HairpinJoin.cover]; trivial
  rcases h with h|h
  · exact (store).left_subset (leftSpin D F j h)
  · exact (store).right_subset (rightSpin D F j h)

/-- The single physical shortening channel lands on the chosen subset of
the fixed joined source. It shares exactly one register at the overlap. -/
def RealizedStage.joinedChannel (V : Set (fixedWindow (H:=H) F)) :=
  Register.channel old joined route routeInj routePhys Z D.disjoint (outputCut D.proximal_subset) D.distalChannel V (D.window_register F V)

theorem RealizedStage.joinedChannel_left {Y V : Set (fixedWindow (H:=H) F)}
    (hy : Y⊆range (Glued.left lft rgt)) (hv : Y⊆V) :
    ((joined).restriction hv).comp (D.joinedChannel F V)=
      ((QChannel.reindex (Register.coordinates old joined route routeInj routePhys Y).symm).comp
        (leftPatch store (outputCut D.proximal_subset) (D.left_register F hy))).comp
          (QChannel.traceRight _ _) :=
  Register.channel_left _ _ _ _ _ _ _ _ _ hv _ _

theorem RealizedStage.joinedChannel_right {Y V : Set (fixedWindow (H:=H) F)}
    (hy : Y⊆range (Glued.right lft rgt)) (hv : Y⊆V) :
    ((joined).restriction hv).comp (D.joinedChannel F V)=
      ((QChannel.reindex (Register.coordinates old joined route routeInj routePhys Y).symm).comp
        (rightPatch store (outputCut D.proximal_subset) D.distalChannel (D.right_register F hy))).comp
          (removeOutside _ _ _) :=
  Register.channel_right _ _ _ _ _ _ _ _ _ hv _ _

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.joinedChannel_left,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.joinedChannel_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
