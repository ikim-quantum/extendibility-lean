import ExtendibilityPaper.SectionNine.ReversePhysicalHost

/-! Fixed-boundary membership of a singly glued state follows directly
from the relative gluing corollary on its physical host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily ImmersedConstraints MarkovTensor
universe u
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (ref : Reference b Q fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] (t : Source H T)
local notation "s" => workingSource H ref.base (8*r) (by positivity) (MainScales.constants_working_width_lt hr hs)
local notation "W" => selectedWitnessRegion b (8*r) fixed (2*r)
local notation "V" => visibleRegion b (8*r)
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b (8*r) fixed (2*r)

theorem glued_mem_physicalFiber_of_host {X Y : Set T} (hXY : X⊆Y)
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X)
    (data : BallDataOn H U Q) {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (e : Z ≃ (P × OriginalBasis (H:=H) ref.base)) (τ : QState (P × FixedBasis H ref))
    (ρ : QState Z) (γ : QState (P × t.RegionBasis X))
    (hγ : γ ∈ (constraints t data Y r (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla
      P (t.regionSites_mono hXY))
    (hvis : ((fromOriginal (8*r) (by positivity) (MainScales.constants_working_width_lt hr hs)
        ref.base).ancilla P).mapState (relabel e ρ) =
      (((j.restrict vW).channel (hj.mono vW) hx).ancilla P).mapState γ)
    (hfixed : ((readout H ref (Region.basePoint ref)).ancilla P).mapState (relabel e ρ)=τ) :
    ρ ∈ physicalFiber ref data hr hs e τ := by
  apply Set.mem_preimage.mpr
  refine ⟨?_,hfixed⟩
  unfold TameSelectedStateFamily.stateSetWithAncilla
  simp only [Set.mem_ofPred_eq]
  change ((fromOriginal (8*r) _ (MainScales.constants_working_width_lt hr hs)
        ref.base).ancilla P).mapState (relabel e ρ) ∈ _
  rw [hvis]
  exact j.channel_mem_informationConvexWithAncilla hj vW hXY hy hx data
    (MainScales.constants_reference_le_data hr hs) P γ hγ

/-- Equality of the singly glued and purified physical marginals from the
relative gluing theorem's host output, joint fixed-collar protection, and
the one-sided quantitative terminal path. -/
theorem host_readout_eq_reference {X Y : Set T} (hXY : X⊆Y)
    (j : SheetLift s t W) (hj : InjOn (s).map W) (hy : range j.lift⊆Y)
    (hx : range (j.restrict vW).lift⊆X) {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L}
    (path : RoundTerminalPath ref c L hQ hL)
    (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D⊆U) (hWD : (s).map '' W⊆D)
    {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (e : Z ≃ (P × OriginalBasis (H:=H) ref.base)) (ψ : QState (P × H.RegionBasis D hD))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
    (ρ η : QState Z) (γ : QState (P × t.RegionBasis X))
    (hγ : γ ∈ (constraints t (BallDataOn.ofFiniteState hU σ) Y r (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla
      P (t.regionSites_mono hXY))
    (hvis : ((fromOriginal (8*r) (by positivity) (MainScales.constants_working_width_lt hr hs)
        ref.base).ancilla P).mapState (relabel e η) =
      (((j.restrict vW).channel (hj.mono vW) hx).ancilla P).mapState γ)
    (href : relabel e ρ = ((FiniteSelectedReference.channel ref.base (8*r) (by positivity)
        (MainScales.constants_working_width_lt hr hs) fixed r hD hj hWD).ancilla P).mapState ψ)
    (hfixed : ((readout H ref (Region.basePoint ref)).ancilla P).mapState (relabel e η)=
       ((FiniteSelectedReference.collarChannel ref (Region.basePoint ref) (8*r) (by positivity)
         (MainScales.constants_working_width_lt hr hs) r hD hj hWD).ancilla P).mapState ψ) :
    η=ρ := by
  apply physicalFiber_subsingleton ref path hr hs hU σ hmicro hsmall hguard hσ e _
  · exact glued_mem_physicalFiber_of_host ref hr hs t hXY j hj hy hx _ e _ η γ hγ hvis hfixed
  · exact reference_mem_physicalFiber ref hr hs hU σ hD hDU hj hWD e ψ hm ρ href

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.host_readout_eq_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
