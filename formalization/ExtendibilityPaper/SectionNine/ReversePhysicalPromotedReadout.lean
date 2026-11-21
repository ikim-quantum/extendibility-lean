import ExtendibilityPaper.SectionNine.ReversePhysicalSheetLabels
import ExtendibilityPaper.SectionNine.ReversePhysicalPromotedProtection
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout ImmersedConstraints
universe u
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (ref : Reference b Q fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] (t : Source H T)
local notation "a" => (8*r)
local notation "haR" => MainScales.constants_working_width_lt hr hs
local notation "s" => workingSource H ref.base a (by positivity) haR
local notation "W" => selectedWitnessRegion b a fixed (2*r)
local notation "V" => visibleRegion b a
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)
local notation "J₀" => (Region.collar ref (Region.basePoint ref)).region
local notation "cV" => original_image_subset_visible a J₀


open FiniteSystem MarkovTensor

/-- Keep the entire physical outer collar through the relative annular
singleton. The state and reference both carry the same enlarged purifier. -/
theorem promoted_marked_annular_readout {X Y O Vbig Wbig C₀ : Set T}
    (hXY : X⊆Y) (hCX : C₀⊆X) (ho : O⊆Vbig) (hxV : X⊆Vbig)
    (hvW : Vbig⊆Wbig) (hyW : Y⊆Wbig) (dis : Disjoint O Y)
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X) (hcap : range ((j.restrict vW).restrict cV).lift⊆C₀)
    {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L} (path : RoundTerminalPath ref c L hQ hL)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hμ : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D Core : Set (Ambient d)} (hD : Bornology.IsBounded D) (hCore : Bornology.IsBounded Core)
    (hDU : D⊆U) (hCoreD : Core⊆D) (hWD : (s).map '' W⊆Core)
    (hi : InjOn t.map (O∪C₀)) (hd : t.map '' (O∪C₀)⊆D) (hCQ : t.map '' C₀⊆Core)
    (exterior : H.regionSites D hD \ H.regionSites Core hCore =
      H.regionSites (t.map '' O) (hD.subset ((image_mono (subset_union_left : O⊆O∪C₀)).trans hd)))
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P×H.RegionBasis D hD))
    (hm : Source.ptQ P ψ=(H.restriction hD hU hDU).mapState σ)
    (γ : QState (P×t.RegionBasis Vbig))
    (hγ : γ∈(constraints t (BallDataOn.ofFiniteState hU σ) Wbig r
      (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P (t.regionSites_mono hvW))
    (hprot : ((t.restriction (union_subset ho (hCX.trans hxV))).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource t hi hD hd).ancilla P).mapState ψ) :
    let e := (basisCast (H:=H.siteBasis) exterior).trans
      (FiniteEmbeddedWitness.basisEquiv t (hi.mono (subset_union_left : O⊆O∪C₀))
        (hD.subset ((image_mono (subset_union_left : O⊆O∪C₀)).trans hd))).symm
    let τ := withOuterSites t.localBasis P (t.regionSites_mono ho) (t.regionSites_mono hxV)
      (disjointSites t (dis.mono_right hXY)) γ
    let ψ' := relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hCore hD hCoreD) e) ψ
    ((t.restriction hx).ancilla (P×t.RegionBasis O)).mapState τ =
      ((FiniteEmbeddedWitness.toSource t ((j.restrict vW).injOn_image (hj.mono vW)) hCore
        ((j.restrict vW).image_eq.symm.subset.trans ((image_mono vW).trans hWD))).ancilla (P×t.RegionBasis O)).mapState ψ' := by
  intro e τ ψ'
  have ok := promote_glued_visible P t (BallDataOn.ofFiniteState hU σ)
    (MainScales.constants_reference_le_data hr hs) hvW ho hxV hyW dis hXY γ hγ
  have prot := promoted_cap_protection t P hD hCore hCoreD hi hd hCQ exterior ho hxV hCX
    (dis.mono_right hXY) γ ψ hprot
  have marg := collarPurification_marginal t hi hD hd P hCore hCoreD exterior ψ
  rw [hm,H.restriction_trans] at marg
  exact host_marginal_on_marked ref hr hs t hXY hCX j hj hy hx hcap path hU σ hμ hsmall hguard hσ
    hCore (hCoreD.trans hDU) hWD (hi.mono subset_union_right) hCQ _ ψ' marg τ ok prot
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.promoted_marked_annular_readout do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
