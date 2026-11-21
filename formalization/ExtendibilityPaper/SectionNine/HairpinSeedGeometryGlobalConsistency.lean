import ExtendibilityPaper.SectionNine.HairpinSeedGeometryPhysicalStage
import ExtendibilityPaper.SectionNine.HairpinJoinedConsistency

/-! The varying finite data windows of the seed all supply the same
global reference on the fixed proximal parent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
open Set Metric
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin HairpinJoin ImmersedConstraints WorkingCollar MovingAnnuli TameStateFamily TameSelectedQuantumChart FiniteSystem
universe u
variable {d n m k : ℕ} {M : PhysicalModel.{u} d} {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
variable {g : GlobalState H.siteBasis} {hk : k ≤ m} (D : RealizedStage M H g hk)
private theorem mulpos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
private theorem lenpos (j : ℕ) {w : ℝ} (h : 0<w) : 0≤((j:ℝ)+2)*w := by positivity
local notation "wid" => MainScales.constants_working_width_lt one_pos M.macroScale
local notation "refRad" => MainScales.constants_reference_le_data one_pos M.macroScale
local notation "hs" => mulpos M.positive
local notation "hst" => D.path.pairHost hs M.K M.rad
local notation "src" => workingSource (reflectedSystem H) (hst 1) (8*1) (by all_goals norm_num) wid
local notation "vis" => visibleRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*(1:ℝ))
local notation "radius₀" => (4*M.W)*M.R
local notation "window₀" => closedBall (0:Hairpin.Ambient d) D.window
local notation "ref" => g.state ((reflectedSystem H).regionSites window₀ isBounded_closedBall)
local notation "data₀" => BallDataOn.ofFiniteState (H:=reflectedSystem H) (V:=window₀) (R:=radius₀) isBounded_closedBall ref

def RealizedStage.visible := (fromOriginal (H:=reflectedSystem H) (8*1) (by all_goals norm_num) wid (hst 1)).mapState D.state

theorem RealizedStage.consistent : IsConsistentOn src (BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=radius₀) g)
    vis 1 refRad D.visible := by
  have hc : IsConsistentOn src data₀ vis 1 refRad D.visible := by
    obtain ⟨ξ,hξ,he⟩ := D.admissible
    let sub := visibleRegion_subset_selectedWitnessRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2)))
      (8*1) (∅ : Set _) (2*1)
    change ((src).restriction sub).mapState ξ=D.visible at he
    rw [←he]
    exact IsConsistentOn.restrict src data₀ hξ sub
  intro q
  let z := q.branch.section ⟨q.center,Metric.mem_ball_self one_pos⟩
  have hz : (src).map z=q.center := q.branch.right_inverse _
  have hb : Metric.ball q.center radius₀⊆window₀ := hz ▸ (D.buffer 1 z)
  let q' : ReferenceQuery src window₀ vis radius₀ 1 := ⟨q.center,q.branch,q.patch_subset,hb⟩
  have hh : ((src).restriction q.patch_subset).mapState D.visible=q.branch.reference data₀ refRad hb := hc q'
  change ((src).restriction q.patch_subset).mapState D.visible=_
  rw [hh]
  unfold BallSection.reference BallDataOn.reference BallDataOn.regionReference
  have eq : (data₀).state q.center hb=(BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=radius₀) g).state q.center q.data_admitted :=
    g.consistent ((reflectedSystem H).regionSites_mono isBounded_ball isBounded_closedBall hb)
  rw [eq]
  rfl

variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
local notation "base" => retainedSource hs M.bound (lenpos n M.positive) F (r:=M.rad) (reflectedSystem H)
local notation "marks" => retainedArms hs M.bound (lenpos n M.positive) F (r:=M.rad)
local notation "tube" => Retraction.finalTube d M.rad (4*M.W/4) (advance d)
local notation "bnd" => 3*(4*M.W)/16
local instance : Fact (0≤advance d) := ⟨(advance_bounds d).1.le⟩
local instance : CompactSpace (HairpinJoin.proximal base marks tube bnd) :=
  compact_left M.positive M.bound F M.rad (reflectedSystem H) (advance d) (advance_bounds d).1.le

theorem RealizedStage.fixed_consistent (Y : Set (HairpinJoin.proximal base marks tube bnd)) :
    IsConsistentOn (proximalSource base marks tube bnd) (BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=radius₀) g)
      Y 1 refRad (protectedState M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d)
        (by norm_num : 0≤8*(1:ℝ)) wid Y D.visible) := by
  exact protectedState_consistent M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d) _ wid _ refRad Y _ D.consistent

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.fixed_consistent do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
