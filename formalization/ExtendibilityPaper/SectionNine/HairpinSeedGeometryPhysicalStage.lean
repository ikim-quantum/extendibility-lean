import ExtendibilityPaper.SectionNine.HairpinSeedGeometryFactored
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryDistal

/-! At each actual weak link the same fixed physical model supplies the
transported marginal, the protected annular density and the distal
shortening operation. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin FiniteSystem MovingAnnuli
open TameStateFamily TameSelectedQuantumChart TameSelectedTransportReadoutPath TameParameterSpace
open WorkingCollar MarkovTensor Retraction ExistenceSmallCMI ImmersedConstraints
universe u
variable {d m k : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d))
variable (g : GlobalState H.siteBasis)
local notation "O" => outputSites H M.W M.rad m k
local notation "bend" => bendSites H M.positive M.rad_gt
local notation "Bₚ" => Prefix (fun j => Basis H.siteBasis (linkSites H M.W M.rad m j)) k
local notation "Cₚ" => Basis H.siteBasis (bend m)
local notation "phys" => physicalElongated (r:=M.rad) g M.positive.le bend (bendSites_behind M.positive M.rad_gt) m k
local notation "tube" => finalTube d M.rad M.W (advance d)
private theorem scalePos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
private theorem eightPos : 0≤8*(1:ℝ) := by norm_num

structure RealizedStage (hk : k ≤ m) where
  path : ChainFinger d M.R M.ε M.positive M.bound m
  window : ℝ
  window_pos : 0<window
  buffer : ∀ t,(path.pairHost (scalePos M.positive) M.K M.rad t).HasDataBuffer (closedBall 0 window) (8*1)
  readouts : UniformReadouts path (scalePos M.positive) M.K M.rad one_pos
    (MainScales.constants_working_width_lt one_pos M.macroScale) (reflectedSystem H) window buffer
  state : QState (OriginalBasis (H:=reflectedSystem H) (path.pairHost (scalePos M.positive) M.K M.rad 1))
  admissible :
    let σ := g.state ((reflectedSystem H).regionSites (closedBall 0 window) isBounded_closedBall)
    state∈TameSelectedNearbyChannel.states (BallDataOn.ofFiniteState (H:=reflectedSystem H) (V:=closedBall 0 window)
      (R:=(4*M.W)*M.R) isBounded_closedBall σ) ∅ one_pos (MainScales.constants_working_width_lt one_pos M.macroScale)
      (MainScales.constants_reference_le_data one_pos M.macroScale)
      ((materialHost (path.pairHost (scalePos M.positive) M.K M.rad) 0 buffer) 1).val
  annular :
    let src := workingSource (reflectedSystem H) (path.pairHost (scalePos M.positive) M.K M.rad 1) (8*1) eightPos
      (MainScales.constants_working_width_lt one_pos M.macroScale)
    let τ := (fromOriginal (H:=reflectedSystem H) (8*1) eightPos (MainScales.constants_working_width_lt one_pos M.macroScale)
      (path.pairHost (scalePos M.positive) M.K M.rad 1)).mapState state
    let σ := g.state ((reflectedSystem H).regionSites (closedBall 0 window) isBounded_closedBall)
    (src.restriction (readouts.rings.large_visible 1)).mapState τ =
      (FiniteEmbeddedWitness.toSource src (readouts.rings.visibleImage_embedded 1) isBounded_closedBall
        (readouts.rings.visibleImage_enclosed 1)).mapState σ
  arm_marginal :
    let τ := (fromOriginal (H:=reflectedSystem H) (8*1) eightPos (MainScales.constants_working_width_lt one_pos M.macroScale)
      (path.pairHost (scalePos M.positive) M.K M.rad 1)).mapState state
    let rawSeed := TransportedSeed.truncate (Seed.factors H M.positive M.bound path readouts M.rad_gt hk)
      (Seed.support H M.positive M.bound path readouts M.rad_gt hk) τ
    (removeOutside _ _ _).mapState rawSeed=marginalAB phys
  proximalSites : Finset H.Site
  distalSites : Finset H.Site
  proximal_subset : proximalSites⊆O
  disjoint : Disjoint proximalSites distalSites
  distalChannel : QChannel (Basis H.siteBasis (O \ proximalSites) × Bₚ × Cₚ) (Basis H.siteBasis distalSites)
  proximal_def : ∀ i,i∈proximalSites ↔ -H.position i∈tube ∧ (-H.position i) 0≤5*M.W/4
  distal_def : ∀ i,i∈distalSites ↔ -H.position i∈tube ∧ 5*M.W/4<(-H.position i) 0
  preservesProximal : ∀ i∈O,(-H.position i) 0≤M.W → i∈proximalSites
  shortened : (tubeOperation (outputCut proximal_subset) distalChannel).mapState phys=siteJoint g disjoint

/-- From a single microscopic global density, each eligible length and
weak-link index gives the raw capped seed with its joint annular reference,
the exact ordered AB marginal, and the physical shortening on that ABC
reference, at the one common geometry chosen before all indices. -/
theorem PhysicalModel.stage {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic)
    (hstep : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) (hm : 1 ≤ m) (hk : k ≤ m) :
    Nonempty (RealizedStage M H g hk) := by
  obtain ⟨F,hF⟩ := M.paths m
  obtain ⟨b,hb,G,⟨S⟩⟩ := hF (reflectedSystem H)
  obtain ⟨ρ,hadm,hr,ha⟩ := exists_terminal_chain_readout H M.positive M.bound F S hk bend
    (bendSites_behind M.positive M.rad_gt) g hμ (by simpa using hseed) M.macroScale hg
  obtain ⟨I,L,hi,hd,T,hI,hL,hkeep,hT⟩ := M.distal H g hg hμ hstep hm hk
  refine ⟨⟨F,b,hb,G,S,ρ,hadm,hr,?_,I,L,hi,hd,T,hI,hL,hkeep,hT⟩⟩
  exact (Seed.tube H M.positive M.bound F S M.rad_gt hk _).trans ha

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.stage do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
