import ExtendibilityPaper.SectionEleven.AnnulusChannel

/-! Recovering the physical support and crossing interaction terms after annulus transport. -/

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

open AnnulusChannel

variable (hp : InjOn (endpoint H p hr hscale).map (selected b fixed r))
variable (hpZ : (endpoint H p hr hscale).map '' (selected b fixed r) ⊆ Z)
variable (hbuf : LTQOBuffers K (endpoint H p hr hscale) (U := U) (W := selected b fixed r)
  (R := R) (r := r) (X := X))

private theorem marginal_map {A B D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (Φ : QChannel A B) (ξ : QState (D × A)) :
    (QChannel.traceLeft D B).mapState ((Φ.ancilla D).mapState ξ) =
      Φ.mapState ((QChannel.traceLeft D A).mapState ξ) :=
  QState.ext (ancilla_traceLeft Φ ξ.val)

variable (hqW : InjOn (endpoint H q hr hscale).map (selected b fixed r))
variable (hqWZ : (endpoint H q hr hscale).map '' (selected b fixed r) ⊆ Z)

include hσ hρ hmicro hsmall hdata γ hp hpZ hqW hbuf in
/-- The channel moves the excitation along a buffered path when the target
reference balls and the fixed collar cover all relevant interactions. -/
theorem mobility_of_buffered_path {Y : Finset H.Site}
    (hXB : X ⊆ H.regionSites Z hZ)
    (hCX : Disjoint (H.regionSites (PhysicalFixedCollar.physicalRegion F)
      (PhysicalFixedCollar.physicalRegion_bounded F)) X)
    (hcover : ∀ i, Disjoint (K.support i) Y →
      ((K.support i ⊆ H.regionSites ((endpoint H q hr hscale).map '' visibleRegion b (8*r))
        (hZ.subset ((image_mono (visibleSubset b fixed r)).trans hqWZ))) ∧
        ∃ z : ReferenceQuery (endpoint H q hr hscale) U (selected b fixed r) R r,
          K.support i ⊆ H.regionSites (Metric.ball z.center r) Metric.isBounded_ball) ∨
      K.support i ⊆ (K.support i \ H.regionSites Z hZ) ∪ H.regionSites (PhysicalFixedCollar.physicalRegion F)
        (PhysicalFixedCollar.physicalRegion_bounded F)) :
    ∃ Φ : QChannel (Basis H.siteBasis (H.regionSites Z hZ)) (Basis H.siteBasis (H.regionSites Z hZ)),
      ZeroOutside K Y (applyLocal Φ ρ) := by
  let s := endpoint H q hr hscale
  let B := H.regionSites Z hZ
  have hVis := visibleSubset b fixed r
  have hVZ := (image_mono hVis).trans hqWZ
  have hw := widthAt hr hscale
  have hrR := MainScales.constants_reference_le_data hr hscale
  let η' : QState (HoleBasis s hZ hVZ) :=
    ρ.state (B \ H.regionSites (s.map '' visibleRegion b (8*r)) (hZ.subset hVZ))
  obtain ⟨Φ, hΦ⟩ := exists_annulusTransport (K := K) (hσ := hσ) (hρ := hρ) (F := F)
    (hr := hr) (hmicro := hmicro) (hsmall := hsmall) (hscale := hscale) (hdata := hdata)
    (γ := γ) (hZ := hZ) (hp := hp)
    (hpZ := hpZ) (hq := hqW.mono hVis) (hqZ := hVZ)
    (hbuf := hbuf) (η := η')
  let θ := applyLocal Φ ρ
  have ha : 0 ≤ 8*r := by linarith only [hr]
  refine ⟨Φ, zeroOutside_of_target_readouts K s hVis hqW (hZ.subset hqWZ) hrR
    hσ hρ hXB hCX ?_ ?_ hcover⟩
  · intro D hD
    let A := Basis H.siteBasis D
    let ξ := jointWindow hD ρ
    have hout := hΦ A ξ (jointWindow_marginal hD ρ)
    have hτ := hout.2
    let ξ' := jointWindow hD θ
    have hm : (Φ.ancilla A).mapState ξ = ξ' := (jointWindow_applyLocal Φ ρ hD).symm
    rw [hm] at hτ
    have hvisible :
        ((FiniteSelectedReference.channel q.val.val (8*r) ha hw fixed r hZ hqW hqWZ).ancilla A).mapState ξ' =
          (((toOriginal (8*r) ha hw q.val.val).comp (FiniteEmbeddedWitness.toSource s (hqW.mono hVis) hZ hVZ)).ancilla A).mapState ξ' := by
      simp only [FiniteSelectedReference.channel, TameSelectedStateFamily.witnessReadout,
        QChannel.mapState_ancilla_comp]
      exact congrArg _ (FiniteEmbeddedWitness.restriction_toSource_ancilla s hqW hZ hqWZ hVis A ξ')
    rw [← hvisible] at hτ
    have hphys := congrArg ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState hτ
    have htransport := (PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state
      F q.val (8*r) ha hw r hZ hqW hqWZ A ξ').symm.trans
        (hphys.trans (PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla_state
          F p.val (8*r) ha hw r hZ hp hpZ A ξ))
    have hCB : H.regionSites (PhysicalFixedCollar.physicalRegion F)
        (PhysicalFixedCollar.physicalRegion_bounded F) ⊆ B := H.regionSites_mono _ _
      (PhysicalFixedCollarReference.physicalRegion_subset F p.val (8*r)
        ha hw r hpZ)
    exact state_union_eq_of_jointWindow _ ((jointWindow_restrict hD hCB θ).symm.trans
        (htransport.trans (jointWindow_restrict hD hCB ρ)))
  · let D : Finset H.Site := ∅
    have hD : Disjoint D B := by simp [D]
    let A := Basis H.siteBasis D
    let ξ := jointWindow hD ρ
    have hout := hΦ A ξ (jointWindow_marginal hD ρ)
    have hm := hout.1
    change ((fromOriginal (8*r) ha hw q.val.val).ancilla A).mapState _ ∈
      (constraints s (BallDataOn.ofGlobalState (U := U) (R := R) σ) (selected b fixed r) r hrR
        ).informationConvexWithAncilla A (s.regionSites_mono hVis) at hm
    rw [QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla,
      ← jointWindow_applyLocal Φ ρ hD] at hm
    obtain ⟨ψ, hψ, he⟩ := hm
    refine ⟨(QChannel.traceLeft A _).mapState ψ, hψ, ?_⟩
    have htr := congrArg (QChannel.traceLeft A _).mapState he
    have ht₁ := marginal_map (s.restriction hVis) ψ
    have ht₂ := marginal_map (FiniteEmbeddedWitness.toSource s
      (hqW.mono hVis) hZ hVZ)
      (jointWindow hD θ)
    have hv := ht₁.symm.trans (htr.trans ht₂)
    rw [jointWindow_marginal hD θ] at hv
    exact hv.trans (congrArg
      (FiniteEmbeddedWitness.fromPhysical s (hqW.mono hVis) (hZ.subset hVZ)).mapState
      (θ.consistent (H.regionSites_mono (hZ.subset hVZ) hZ hVZ)))

end ExtendibilityPaper.SectionEleven
