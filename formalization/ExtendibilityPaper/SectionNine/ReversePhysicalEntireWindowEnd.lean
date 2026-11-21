import ExtendibilityPaper.SectionNine.ReversePhysicalEnlargedReadout
import ExtendibilityPaper.SectionNine.ReversePhysicalEndReadout

/-! A single old bridge vacuum and the Section 8 cap recovery produce
one positive cap state that reads the entire finite purification window
on the chosen physical arm, including the round exterior collar. -/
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
theorem exists_entire_window_end_readout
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
    {Core : Set (Ambient d)} (hCore : Bornology.IsBounded Core) (hCoreD : Core⊆D)
    (hWCore : (s).map '' W⊆Core) (J : Set T) (hleft : J⊆CL) (hout : t.map '' J=D \ Core)
    {K : Set T} (hK : range (j.restrict vW).lift=K) :
    let incoming := (e.pullback hbW).mapState η
    let cap := relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P ρ)
    let bridge := relabel g.rightCoordinates (g.rightVisible incoming)
    ∃ (γ : QState (P × t.RegionBasis X)) (hKV : J∪K⊆X) (hi : InjOn t.map (J∪K)) (hd : t.map '' (J∪K)⊆D),
      ((t.restriction hKV).ancilla P).mapState γ=((toSource t hi hD hd).ancilla P).mapState ψ ∧
      groupLeft (groupLeft (relabel (g.visibleCoordinatesWith noSeam P) γ)) =
        (amplifyLeft (C:=D₀) (fromVisibleLeft F cap)).mapState bridge := by
  subst K
  have hKW : bridgeOverlap g⊆WB := inter_subset_left.trans g.intoR
  obtain ⟨hk,hku,hcons,hvac⟩ := cut_witness_single_vacuum o hU σ hrQ e he hKW hbW hoA ho hou hseam η hη hv
  obtain ⟨γ,hc,hcd,hγ,hprot,hform⟩ := exists_single_end_gluing g hD hU hDU hL hLD σ P ψ hm
    ((e.pullback hbW).mapState η) hKW hk hku Subset.rfl hvac hrQ F noSeam hglue hcons
  let K := range (j.restrict vW).lift
  let C₀ := range ((j.restrict vW).restrict cV).lift
  have cK : C₀⊆K := (j.restrict vW).range_restrict cV
  have cL : J∪C₀⊆CL := union_subset hleft hcap
  let hi := hc.mono cL
  let hd := (image_mono cL).trans hcd
  have hprotected : ((t.restriction (cL.trans g.leftCore_subset)).ancilla P).mapState γ =
      ((toSource t hi hD hd).ancilla P).mapState ψ := by
    rw [←t.restriction_trans_ancilla cL g.leftCore_subset P γ,hprot,restriction_toSource_ancilla]
  let base := range j.lift
  have hbase : t.map '' base⊆Core := j.image_eq.symm.subset.trans hWCore
  have hKbase : K⊆base := j.range_restrict vW
  have hCCore : t.map '' C₀⊆Core := (image_mono (cK.trans hKbase)).trans hbase
  have dis : Disjoint J base := Set.disjoint_left.mpr fun i h iBase => by
    have h1 := mem_image_of_mem t.map h
    rw [hout] at h1
    exact h1.2 (hbase (mem_image_of_mem t.map iBase))
  have outside : Disjoint (t.map '' J) Core := by
    rw [hout]
    exact Set.disjoint_left.mpr fun _ h k => h.2 k
  have extEq : H.regionSites D hD \ H.regionSites Core hCore =
      H.regionSites (t.map '' J) (hD.subset ((image_mono (subset_union_left : J⊆J∪C₀)).trans hd)) := by
    ext i
    simp only [Finset.mem_sdiff,H.mem_regionSites,hout,Set.mem_sdiff]
  obtain ⟨hkv,hik,hdk,m⟩ := enlarged_marked_annular_readout ref hr hs t hKbase cK
    (hleft.trans g.leftCore_subset) hx g.visible_subset_witness hy dis j hj Subset.rfl Subset.rfl Subset.rfl
    path hU σ hμ hsmall hguard hσ hD hCore hDU hCoreD hWCore hi hd hCCore extEq P ψ hm γ hγ hprotected outside
  exact ⟨γ,hkv,hik,hdk,m,hform⟩
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_entire_window_end_readout do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
     throwError "Unexpected axiom {ax}"
