import ExtendibilityPaper.SectionNine.ReversePhysicalRetainedChannel
import ExtendibilityPaper.SectionNine.ReversePhysicalSheetLabels
import ExtendibilityPaper.SectionNine.ReversePhysicalSingleEnd
import ExtendibilityPaper.SectionNine.ReversePhysicalBridgeVacuum

/-! A single state carries the actual cap channel formula and the
manuscript marginal on its specified retained tensor factors. The
incoming bridge witness is pulled from the original separate sector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option quotPrecheck false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout ImmersedConstraints
open SectionEight SectionEight.BoundaryQuantum MarkovGluing MarkovTensor FiniteEmbeddedWitness
universe u z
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

variable {L B O : Type*} [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace O] [CompactSpace O] {sL : Source H L} {sB : Source H B} {o : Source H O}
  {VL WL : Set L} {VB WB : Set B} {X Y : Set T} (g : Placement sL sB t VL WL VB WB X Y r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VB)
local notation "D₀" => t.RegionBasis (CR \ g.C)
variable {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hU : Bornology.IsBounded U) (hDU : D⊆U)
variable (hL : InjOn sL.map WL) (hLD : sL.map '' WL⊆D)
variable (σ : H.RegionState U hU)
variable (P : Type z) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
  (hm : Source.ptQ P ψ=(H.restriction hD hU hDU).mapState σ)
local notation "ρ" => (((toSource sL hL hD hLD).ancilla P).mapState ψ)
local notation "data" => (BallDataOn.ofFiniteState (R:=Q) hU σ)
local notation "hrQ" => (MainScales.constants_reference_le_data hr hs)

include hm in
theorem single_cap_matches_reference
    (noSeam : Disjoint (t.regionSites CL) (t.regionSites CR))
    (F : QChannel (t.RegionBasis g.B) (t.RegionBasis g.B × t.RegionBasis g.C))
    (hglue : PurifiedCapGluingWith.{_,_,_,_,z,_} g noSeam data hrQ F)
    (e : SourceEmbedding sB o) (he : IsEmbedding e.map)
    {OW OA : Set O} (hbW : e.map '' WB⊆OW) (hoA : OA⊆OW) (ho : InjOn o.map OA) (hou : o.map '' OA⊆U)
    (hseam : e.map '' bridgeOverlap g⊆OA)
    (η : o.RegionState OW) (hη : IsConsistentOn o data OW r hrQ η)
    (hv : (o.restriction hoA).mapState η=(toSource o ho hU hou).mapState σ)
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X)
    (hcap : range ((j.restrict vW).restrict cV).lift⊆CL)
    {c : Ambient d} {R₀ : ℝ} {hQ : 0<Q} {hR₀ : 4*Q≤R₀}
    (path : RoundTerminalPath ref c R₀ hQ hR₀)
    {micro : ℝ} (hμ : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    (hWD : (s).map '' W⊆D)
    {ret : Set T} (hC : g.C⊆ret) (hR : ret⊆CR)
    (hK : range (j.restrict vW).lift=CL ∪ ret) :
    let incoming := (e.pullback hbW).mapState η
    let cap := relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P ρ)
    let bridge := relabel g.rightCoordinates (g.rightVisible incoming)
    let K := CL ∪ ret
    let parts := retained_parts g noSeam hC hR
    ∃ (hi : InjOn t.map K) (hd : t.map '' K⊆D),
      (amplifyLeft (fromVisibleLeft F cap)).mapState
        (((FiniteSystem.restriction (H:=t.localBasis) (t.regionSites_mono (Set.sdiff_subset_sdiff_left hR))).ancilla
          (t.RegionBasis g.C)).mapState bridge) =
      groupLeft (groupLeft (relabel (parts.withSpectator t.localBasis P)
        (((toSource t hi hD hd).ancilla P).mapState ψ))) := by
  obtain ⟨γ,hKV,hi,hd,he,hf⟩ := exists_end_readout ref hr hs t g hD hU hDU hL hLD σ P ψ hm noSeam F
    hglue e he hbW hoA ho hou hseam η hη hv j hj hy hx hcap path hμ hsmall hguard hσ hWD hK
  let cap := relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P ρ)
  let bridge := relabel g.rightCoordinates (g.rightVisible ((e.pullback hbW).mapState η))
  have hh := retained_channel g noSeam hC hR hKV P γ (fromVisibleLeft F cap) bridge hf
  rw [he] at hh
  exact ⟨hi,hd,hh.symm⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.single_cap_matches_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
