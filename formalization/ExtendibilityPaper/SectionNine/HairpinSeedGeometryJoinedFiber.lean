import ExtendibilityPaper.SectionNine.HairpinSeedGeometryFixedReadouts
import ExtendibilityPaper.SectionNine.HairpinSeedGeometrySmallStages

/-! Compactness yields an exact joint-vacuum state on the one chosen
joined source, whose annuli and outer window precede all chain lengths. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin ImmersedConstraints FiniteSystem MarkovTensor ExistenceSmallCMI
universe u
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
local notation "joined" => fixedSource (H:=H) F
local notation "refRad" => MainScales.constants_reference_le_data one_pos M.macroScale
local notation "data₀" => BallDataOn.ofGlobalState (H:=reflectedSystem H) (U:=univ) (R:=(4*M.W)*M.R) g
local notation "rings" => joinedRings (H:=H) F
local notation "vacuum" => joinedAnchor (H:=H) (g:=g) F
local notation "bend" => bendSites H M.positive M.rad_gt
local notation "phys" => physicalElongated (r:=M.rad) g M.positive.le bend (bendSites_behind M.positive M.rad_gt)
private theorem prefix_nonempty (B : ℕ → Type*) [∀ i, Nonempty (B i)] : ∀ i,Nonempty (Prefix B i)
  | 0 => ⟨PUnit.unit⟩
  | i+1 => ⟨Classical.choice (prefix_nonempty B i),Classical.choice (inferInstance : Nonempty (B i))⟩

theorem PhysicalModel.joined_fiber {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0<micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {A W V : Set (fixedWindow (H:=H) F)} (hV : W⊆V) (ha : A⊆rings) (hA : A⊆W) :
    (Sigma11 joined data₀ W V A hA hV vacuum 1 refRad).Nonempty := by
  obtain ⟨k,hk,hD,ht⟩ := M.small_stages H g hg hμ hseed hstep D dim
  let stage := fun i => Classical.choice (hD i)
  letI : ∀ i,Nonempty (Prefix (fun j => Basis H.siteBasis (linkSites H M.W M.rad (i+1) j)) (k i)) :=
    fun i => prefix_nonempty _ _
  exact sigma11_nonempty_of_hairpins joined data₀ hV refRad hA vacuum
    (fun i => phys (i+1) (k i)) (fun i => (stage i).rawSeed) (fun i => (stage i).fixed_readouts F hV ha hA) ht

/-- On any chosen parts of the two marked annuli, the actual physical
readout is the marginal of the single original global state. The window
only has to contain those chosen parts. -/
theorem PhysicalModel.joined_vacuum {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0<micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {A W V : Set (fixedWindow (H:=H) F)} (hV : W⊆V) (ha : A⊆rings) (hA : A⊆W) :
    let hI := (joinedRings_embedded (H:=H) F).mono ha
    let hb := (isCompact_range (joined).continuous_map).isBounded.subset (image_subset_range (joined).map A)
    ∃ τ, τ∈informationConvexOn joined data₀ W V hV 1 refRad ∧
      (FiniteEmbeddedWitness.toPhysical joined hI hb).mapState (((joined).restriction hA).mapState τ)=
        g.state ((reflectedSystem H).regionSites ((joined).map '' A) hb) := by
  obtain ⟨τ,hinfo,hvac⟩ := M.joined_fiber H g F hg hμ hseed hstep D dim hV ha hA
  refine ⟨τ,hinfo,?_⟩
  rw [hvac,joinedAnchor_subannuli (g:=g) F ha]
  exact FiniteEmbeddedWitness.toPhysical_fromPhysical _ _ _ _


end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.joined_vacuum do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
