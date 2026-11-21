import ExtendibilityPaper.SectionNine.ReversePhysicalNativeMarginal

/-! Recover the restriction on the literal host occurrence labels from
the native annular readout. The images of the selected sheet and its host
occurrences have exactly the same physical spins. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift
open Topology Set FiniteSystem Matrix ImmersedConstraints FiniteEmbeddedWitness
variable {E M T : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace M] [CompactSpace M] [TopologicalSpace T] [CompactSpace T]
  {s : Source H M} {t : Source H T} {W : Set M} (j : SheetLift s t W)

omit [ProperSpace E] [CompactSpace M] [CompactSpace T] in
theorem image_eq : s.map '' W = t.map '' range j.lift := by
  apply Subset.antisymm j.image_subset
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x.val,x.property,(j.physical x).symm⟩

private theorem restriction_injective_of_eq {X Y : Set E}
    (hY : Bornology.IsBounded Y) (hXY : X⊆Y) (eq : X=Y) :
    Function.Injective (H.restriction (hY.subset hXY) hY hXY).toLinearMap := by
  subst Y
  intro x y h
  exact (restriction_self (H:=H.siteBasis) x).symm.trans (h.trans (restriction_self y))

/-- If the native visible density equals a pullback of the physical
reference, its literal restriction in the host tensor product does too. -/
theorem host_restriction_of_native {Y : Set T} (hy : range j.lift⊆Y) (hw : InjOn s.map W)
    {D : Set E} (hD : Bornology.IsBounded D) (hWD : s.map '' W⊆D)
    (P : Type*) [Fintype P] [DecidableEq P] (γ : QState (P × t.RegionBasis Y))
    (ψ : QState (P × H.RegionBasis D hD))
    (hn : ((j.channel hw hy).ancilla P).mapState γ=((toSource s hw hD hWD).ancilla P).mapState ψ) :
    ((t.restriction hy).ancilla P).mapState γ=
      ((toSource t (j.injOn_image hw) hD (j.image_eq.symm.subset.trans hWD)).ancilla P).mapState ψ := by
  let ht := j.injOn_image hw
  let hTD := j.image_eq.symm.subset.trans hWD
  let hb := hD.subset hTD
  let q := (toSource s hw hb j.image_subset).comp (toPhysical t ht hb)
  have inj : Function.Injective q.toLinearMap := by
    intro X Y h
    apply reindex_injective (basisEquiv t ht hb)
    apply restriction_injective_of_eq hb j.image_subset j.image_eq
    exact reindex_injective (basisEquiv s hw (hb.subset j.image_subset)).symm h
  apply QState.ext
  ext ⟨p,x⟩ ⟨p',y⟩
  let X := bipartiteBlock γ.val p p'
  let Z := bipartiteBlock ψ.val p p'
  have h := congrArg (fun τ => bipartiteBlock τ.val p p') hn
  change (j.channel hw hy).toLinearMap X=(toSource s hw hD hWD).toLinearMap Z at h
  have href := j.channel_toSource hw Subset.rfl ht hD hTD Z
  have hq : q.toLinearMap ((t.restriction hy).toLinearMap X)=q.toLinearMap
      ((t.restriction Subset.rfl).toLinearMap ((toSource t ht hD hTD).toLinearMap Z)) :=
    h.trans href.symm
  exact congrFun (congrFun ((inj hq).trans (restriction_self _)) x) y

end ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift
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

/-- The full protected density on every occurrence of the marked visible annulus, in the actual singly glued tensor product. -/
theorem host_marginal_on_marked {X Y C : Set T} (hXY : X⊆Y) (hCX : C⊆X)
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
    ((t.restriction hx).ancilla P).mapState γ=
      ((FiniteEmbeddedWitness.toSource t ((j.restrict vW).injOn_image (hj.mono vW)) hD
        ((j.restrict vW).image_eq.symm.subset.trans ((image_mono vW).trans hWD))).ancilla P).mapState ψ := by
  have h := native_marginal_eq ref hr hs t hXY hCX j hj hy hx hcap path hU σ hmicro hsmall
    hguard hσ hD hDU hWD hC hCD P ψ hm γ hγ hprotect
  unfold FiniteSelectedReference.channel TameSelectedStateFamily.witnessReadout at h
  rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp] at h
  have hmarg := congrArg ((fromOriginal a (by positivity) haR ref.base).ancilla P).mapState h
  rw [fromOriginal_toOriginal_ancilla,fromOriginal_toOriginal_ancilla] at hmarg
  unfold TameSelectedStateFamily.visibleReadout FiniteSelectedReference.witnessChannel at hmarg
  rw [FiniteEmbeddedWitness.restriction_toSource_ancilla] at hmarg
  exact (j.restrict vW).host_restriction_of_native hx (hj.mono vW) hD ((image_mono vW).trans hWD)
    P γ ψ hmarg

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.host_marginal_on_marked do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
