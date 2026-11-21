import ExtendibilityPaper.SectionNine.ReversePhysicalCapProtection

/-! Literal equality between the singly glued readout and the finite
purification marginal using the full cap protected by Section 8.
The readout channels and both sets of site labels are constructed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false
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

/-- The native annulus readouts agree directly as density operators. The
glued host only supplies its ordinary Section 8 positive extension and its
protected cap marginal. No fixed-collar or annulus density equality is an input. -/
theorem native_marginal_eq {X Y C : Set T} (hXY : X⊆Y) (hCX : C⊆X)
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X)
    (hcap : range ((j.restrict vW).restrict cV).lift⊆C)
    {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L}
    (path : RoundTerminalPath ref c L hQ hL)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D⊆U) (hWD : (s).map '' W⊆D)
    (hC : InjOn t.map C) (hCD : t.map '' C⊆D)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
    (γ : QState (P × t.RegionBasis X))
    (hγ : γ ∈ (constraints t (BallDataOn.ofFiniteState hU σ) Y r (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla
      P (t.regionSites_mono hXY))
    (hprotect : ((t.restriction hCX).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource t hC hD hCD).ancilla P).mapState ψ) :
    ( (toOriginal a (by positivity) haR ref.base).ancilla P).mapState
      ((((j.restrict vW).channel (hj.mono vW) hx).ancilla P).mapState γ)=
      ((FiniteSelectedReference.channel ref.base a (by positivity) haR fixed r hD hj hWD).ancilla P).mapState ψ := by
  let p := ref.base
  let vis := (((j.restrict vW).channel (hj.mono vW) hx).ancilla P).mapState γ
  let η := ((toOriginal a (by positivity) haR p).ancilla P).mapState vis
  let ξ := ((FiniteSelectedReference.channel p a (by positivity) haR fixed r hD hj hWD).ancilla P).mapState ψ
  let τ := ((FiniteSelectedReference.collarChannel ref (Region.basePoint ref) a (by positivity)
    haR r hD hj hWD).ancilla P).mapState ψ
  have hτ : ((readout H ref (Region.basePoint ref)).ancilla P).mapState η=τ := by
    have hprot := (j.restrict vW).protected_subset (hj.mono vW) cV hCX hx hcap hC hD hCD P ψ γ hprotect
    have hsub := originalSubsetReadout_toOriginal_ancilla p a (by positivity) haR J₀ P vis.val
    change (((coordinates H ref (Region.basePoint ref)).comp (originalSubsetReadout p J₀)).ancilla P).mapState η =
      (((coordinates H ref (Region.basePoint ref)).comp
        (FiniteSelectedReference.subsetChannel p a _ haR fixed r hD hj hWD J₀)).ancilla P).mapState ψ
    rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
    apply congrArg ((coordinates H ref (Region.basePoint ref)).ancilla P).mapState
    unfold FiniteSelectedReference.subsetChannel
    rw [QChannel.mapState_ancilla_comp]
    exact (QState.ext hsub).trans (congrArg (((originalEmbedding (H:=H) a _ haR p).fromTarget J₀).ancilla P).mapState hprot)
  have hξ := FiniteSelectedReferenceWindow.channel_mem_relativeStateSetWithAncilla
    a (by positivity) haR r hU hD hDU σ ref (Region.basePoint ref) hj hWD hr
    (MainScales.constants_reference_le_data hr hs) (by linarith) P ψ hm
  have hmem : η ∈ stateSetWithAncilla ref (BallDataOn.ofFiniteState hU σ) a (by positivity) haR hr
      (MainScales.constants_reference_le_data hr hs) (by linarith) P τ (Region.basePoint ref) := by
    refine ⟨?_,hτ⟩
    unfold TameSelectedStateFamily.stateSetWithAncilla
    simp only [Set.mem_ofPred_eq]
    change ((fromOriginal a _ haR p).ancilla P).mapState (((toOriginal a _ haR p).ancilla P).mapState vis) ∈ _
    rw [fromOriginal_toOriginal_ancilla]
    exact j.channel_mem_informationConvexWithAncilla hj vW hXY hy hx _ (MainScales.constants_reference_le_data hr hs) P γ hγ
  have single := terminal_relative_fiber_eq_singleton path hr hs H U hU σ hmicro hsmall hguard hσ P τ ξ hξ
  exact Set.mem_singleton_iff.mp (single ▸ hmem)
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.native_marginal_eq do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
