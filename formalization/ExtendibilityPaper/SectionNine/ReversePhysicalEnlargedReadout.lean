import ExtendibilityPaper.SectionNine.ReversePhysicalPromotedReadout

/-! Recover literal equality on the original outer physical collar and
the marked annulus after the fixed-boundary singleton comparison. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Set FiniteSystem Matrix ImmersedConstraints MarkovTensor
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X) (P : Type*) [Fintype P] [DecidableEq P]
  {O C T V : Set X}
variable {D Q : Set E} (hD : Bornology.IsBounded D) (hQ : Bornology.IsBounded Q) (hQD : Q⊆D)
  (hi : InjOn s.map (O∪C)) (hd : s.map '' (O∪C)⊆D) (hCQ : s.map '' C⊆Q)
local notation "hbO" => (hD.subset ((image_mono (subset_union_left : O⊆O∪C)).trans hd))

theorem recover_protected_union (exterior : H.regionSites D hD \ H.regionSites Q hQ = H.regionSites (s.map '' O) hbO)
    (ho : O⊆T) (hV : V⊆T) (hc : C⊆V) (sep : Disjoint O V)
    (γ : QState (P×s.RegionBasis T)) (ψ : QState (P×H.RegionBasis D hD)) :
    let eq := (basisCast (H:=H.siteBasis) exterior).trans
      (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) hbO).symm
    let γ' := withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hV)
      (disjointSites s sep) γ
    let ψ' := relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hQ hD hQD) eq) ψ
    ((s.restriction hc).ancilla (P×s.RegionBasis O)).mapState γ' =
      ((FiniteEmbeddedWitness.toSource s (hi.mono (subset_union_right : C⊆O∪C)) hQ hCQ).ancilla (P×s.RegionBasis O)).mapState ψ' →
    ((s.restriction (union_subset ho (hc.trans hV))).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource s hi hD hd).ancilla P).mapState ψ := by
  intro eq γ' ψ' hm
  apply relabel_injective ((Equiv.prodCongr (Equiv.refl P) (regionSplit s (rfl : O∪C=O∪C) (sep.mono_right hc))).trans
    (Equiv.prodAssoc _ _ _).symm)
  rw [pair_readout_on_inner_window s (sep.mono_right hc) hi hD hd P hQ hQD hCQ exterior ψ]
  have hu := extract_outer_union s P ho (hc.trans hV) (sep.mono_right hc) γ
  apply hu.symm.trans
  have h₁ := withOuterSites_restrict s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hV)
    (disjointSites s sep) (s.regionSites_mono hc) γ
  exact h₁.symm.trans hm
end ExtendibilityPaper.SectionNine.ReversePhysical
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

theorem enlarged_marked_annular_readout {X Y O Vbig Wbig C₀ : Set T}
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
      ((FiniteEmbeddedWitness.toSource t hi hD hd).ancilla P).mapState ψ)
    (houtside : Disjoint (t.map '' O) Core) :
    let K := range (j.restrict vW).lift
    ∃ (hOK : O∪K⊆Vbig) (hiK : InjOn t.map (O∪K)) (hdK : t.map '' (O∪K)⊆D),
    ((t.restriction hOK).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource t hiK hD hdK).ancilla P).mapState ψ := by
  intro K
  have hh := promoted_marked_annular_readout ref hr hs t hXY hCX ho hxV hvW hyW dis j hj hy hx hcap path
    hU σ hμ hsmall hguard hσ hD hCore hDU hCoreD hWD hi hd hCQ exterior P ψ hm γ hγ hprot
  have hK : InjOn t.map K := (j.restrict vW).injOn_image (hj.mono vW)
  have hKcore : t.map '' K⊆Core := (j.restrict vW).image_eq.symm.subset.trans ((image_mono vW).trans hWD)
  have hO : InjOn t.map O := hi.mono subset_union_left
  have hall : InjOn t.map (O∪K) := by
    intro x X y Y eq
    rcases X with X | X <;> rcases Y with Y | Y
    · exact hO X Y eq
    · exact (Set.disjoint_left.mp houtside (mem_image_of_mem t.map X) (eq.symm ▸ hKcore (mem_image_of_mem t.map Y))).elim
    · exact (Set.disjoint_left.mp houtside (mem_image_of_mem t.map Y) (eq ▸ hKcore (mem_image_of_mem t.map X))).elim
    · exact hK X Y eq
  have hDall : t.map '' (O∪K)⊆D := by
    rw [Set.image_union]
    exact union_subset ((image_mono (subset_union_left : O⊆O∪C₀)).trans hd) (hKcore.trans hCoreD)
  refine ⟨union_subset ho (hx.trans hxV),hall,hDall,?_⟩
  exact recover_protected_union t P hD hCore hCoreD hall hDall hKcore exterior ho hxV hx
    (dis.mono_right hXY) γ ψ hh
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.enlarged_marked_annular_readout do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
     throwError "Unexpected axiom {ax}"
