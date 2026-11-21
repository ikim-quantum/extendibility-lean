import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformModel
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCutShape
import ExtendibilityPaper.SectionNine.HairpinChainShortening

/-! The raw shortening operation on the same extended endpoint and ordered
prefix as the transported seed. Only the distal factors enter the channel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin Retraction FiniteSystem MarkovTensor ExistenceSmallCMI
universe u
variable {d : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d))
variable {m k : ℕ} (g : GlobalState H.siteBasis)
theorem PhysicalModel.rad_gt : M.W<M.rad := by
  have h := M.separated
  nlinarith [M.positive,mul_le_mul_of_nonneg_left M.bound M.positive.le]

local notation "O" => outputSites H M.W M.rad m k
local notation "bend" => bendSites H M.positive M.rad_gt
local notation "B" => Prefix (fun j => Basis H.siteBasis (linkSites H M.W M.rad m j)) k
local notation "C" => Basis H.siteBasis (bend m)
local notation "ref" => physicalElongated (r:=M.rad) g M.positive.le bend (bendSites_behind M.positive M.rad_gt) m k
local notation "tube" => finalTube d M.rad M.W (advance d)

/-- The actual shortening on the weak-link reference, in endpoint cut
coordinates. The first two finite sets are the proximal and distal pieces
of one fixed tube and are characterized independently of m and k. -/
theorem PhysicalModel.distal {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0<micro)
    (hsmall : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (hm : 1≤m) (hk : k≤m) :
    ∃ (I L : Finset H.Site) (hi : I⊆O) (hd : Disjoint I L)
      (T : QChannel (Basis H.siteBasis (O \ I) × B × C) (Basis H.siteBasis L)),
      (∀ i,i∈I ↔ -H.position i∈tube ∧ (-H.position i) 0≤5*M.W/4) ∧
      (∀ i,i∈L ↔ -H.position i∈tube ∧ 5*M.W/4<(-H.position i) 0) ∧
      (∀ i∈O,(-H.position i) 0≤M.W → i∈I) ∧
      (tubeOperation (outputCut hi) T).mapState ref=siteJoint g hd := by
  obtain ⟨I,K,L,hi,hIK,hIL,hj,hK,v,T,hI,hKs,hL,he,hT⟩ := chain_shortening_data H g M.wide M.rad_gt
    M.strideBound M.steps M.stepWidth hg (M.shortening _ hμ hsmall) hm hk
  refine ⟨I,L,hi,hIL,feedDistal v hK T,hI,hL,?_,?_⟩
  · intro i hio hp
    exact (hI i).mpr ⟨Shape.output_in_final H M.positive hk hio hp,by linarith [M.positive]⟩
  · rw [←he]
    exact tube_on_global (outputCut hi) g hj hIL hK (Equiv.refl _) v T hT

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.distal do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
