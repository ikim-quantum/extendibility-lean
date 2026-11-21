import ExtendibilityPaper.SectionEleven.SourceAnnulus
import ExtendibilityPaper.SectionEleven.Refill
import ExtendibilityPaper.MainRelativeTransport
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.SectionEleven.TargetEnergy

/-! The hole-moving channel on a bounded physical host. Given a buffered
fixed-boundary path with embedded endpoints, LTQO supplies its input witness.
The output on the physical target annulus has an extension consistent with
the reference. The exterior and the fixed outer collar retain their joint density. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionEleven
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe WorkingCollar
open FiniteSystem SectionTen TameStateFamily ImmersedConstraints

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U Z : Set (Ambient d)}
variable {ι : Type*} (K : LocalHamiltonian H.siteBasis ι) {X : Finset H.Site}
variable {σ ρ : GlobalState H.siteBasis} (hσ : ZeroOutside K ∅ σ) (hρ : ZeroOutside K X ρ)
variable (F : Reference b R fixed) (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U := U) (R := R) σ)
  (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U} (γ : Path p q)
variable (hZ : Bornology.IsBounded Z)

namespace AnnulusChannel

abbrev widthAt (hr : 0 < r) (hscale : r ≤ (MainScales.constants d).macroscopic*R) :=
  MainScales.constants_working_width_lt hr hscale

abbrev endpoint (H : AmbientSpinSystem.{0,u} (Ambient d))
    {F' : Reference b R fixed} (x : BufferedRegion F' (8*r) U)
    (hr : 0 < r) (hscale : r ≤ (MainScales.constants d).macroscopic*R) :=
  workingSource H x.val.val (8*r) (by linarith only [hr]) (widthAt hr hscale)

abbrev selected (b : SmoothBoundary d M N) (fixed : Set N) (r : ℝ) :=
  selectedWitnessRegion b (8*r) fixed (2*r)

abbrev visibleSubset (b : SmoothBoundary d M N) (fixed : Set N) (r : ℝ) :=
  visibleRegion_subset_selectedWitnessRegion b (8*r) fixed (2*r)

end AnnulusChannel

open AnnulusChannel

variable (hp : InjOn (endpoint H p hr hscale).map (selected b fixed r))
variable (hpZ : (endpoint H p hr hscale).map '' (selected b fixed r) ⊆ Z)
variable (hq : InjOn (endpoint H q hr hscale).map (visibleRegion b (8*r)))
variable (hqZ : (endpoint H q hr hscale).map '' (visibleRegion b (8*r)) ⊆ Z)
variable (hbuf : LTQOBuffers K (endpoint H p hr hscale) (U := U) (W := selected b fixed r)
  (R := R) (r := r) (X := X))
variable (η : QState (HoleBasis (endpoint H q hr hscale) hZ hqZ))

include hσ hρ hmicro hsmall hdata γ hbuf η in
/-- A single CPTP map on Z works for every finite correlated exterior. It
discards the original hole, transports the remaining state along the path
and fills the final hole. -/
theorem exists_annulusTransport :
    ∃ Φ : QChannel (H.RegionBasis Z hZ) (H.RegionBasis Z hZ),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A], ∀ ξ : QState (A × H.RegionBasis Z hZ),
        (QChannel.traceLeft A _).mapState ξ = ρ.state (H.regionSites Z hZ) →
        (((toOriginal (8*r) (by linarith only [hr]) (widthAt hr hscale) q.val.val).comp
          (FiniteEmbeddedWitness.toSource (endpoint H q hr hscale) hq hZ hqZ)).ancilla A).mapState
            ((Φ.ancilla A).mapState ξ) ∈
          TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofGlobalState (U := U) σ)
            (8*r) (by linarith only [hr]) (widthAt hr hscale) hr
            (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A
            (((FiniteSelectedReference.collarChannel F p.val (8*r) (by linarith only [hr])
              (widthAt hr hscale) r hZ hp hpZ).ancilla A).mapState ξ) q.val := by
  let refData := BallDataOn.ofGlobalState (U := U) (R := R) σ
  let hw := widthAt hr hscale
  let hrR := MainScales.constants_reference_le_data hr hscale
  let readSource := FiniteSelectedReference.channel p.val.val (8*r) (by linarith only [hr])
    hw fixed r hZ hp hpZ
  let move := ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} refData F.base fixed
    hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).forward
  let fill := (refill (endpoint H q hr hscale) hq hZ hqZ η).comp
    (fromOriginal (8*r) (by linarith only [hr]) hw q.val.val)
  refine ⟨fill.comp (move.comp readSource), ?_⟩
  intro A _ _ ξ hξ
  let τ := ((FiniteSelectedReference.collarChannel F p.val (8*r)
    (by linarith only [hr]) hw r hZ hp hpZ).ancilla A).mapState ξ
  have hsource : (readSource.ancilla A).mapState ξ ∈
      TameRelativeStateFamily.stateSetWithAncilla F refData (8*r) (by linarith only [hr]) hw hr hrR
        (by linarith only [hr]) A τ p.val := by
    refine ⟨?_, QState.ext (FiniteSelectedReference.readout_channel_ancilla F p.val
      (8*r) (by linarith only [hr]) hw r hZ hp hpZ A ξ.val)⟩
    apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    let ψ := FiniteSelectedReference.witnessChannel p.val.val (8*r) (by linarith only [hr])
      hw fixed r hZ hp hpZ
    refine ⟨(ψ.ancilla A).mapState ξ, ?_, (QChannel.mapState_ancilla_comp _ _ _).symm⟩
    change IsConsistentOn (endpoint H p hr hscale) refData (selected b fixed r) r hrR ((QChannel.traceLeft A _).mapState _)
    have ht : (QChannel.traceLeft A _).mapState ((ψ.ancilla A).mapState ξ) =
        ψ.mapState ((QChannel.traceLeft A _).mapState ξ) := QState.ext (ancilla_traceLeft ψ ξ.val)
    rw [ht, hξ]
    exact excitedSource_consistent K (endpoint H p hr hscale) hp hZ hpZ hσ hρ hrR hbuf
  let rel := TameRelativeTransport.bufferedRelativeTransport F refData hr hmicro hsmall hscale hdata A τ
  have hout := (rel.transport.comparison γ).forward_mem _ hsource
  rw [TameRelativeTransport.bufferedRelativeTransport_forward F refData hr hmicro hsmall hscale hdata A τ γ] at hout
  simp only [fill, QChannel.mapState_ancilla_comp, read_refill_ancilla, toOriginal_fromOriginal_ancilla]
  exact hout

end ExtendibilityPaper.SectionEleven
