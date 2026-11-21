import ExtendibilityPaper.Quantum.TameNearbyBidirectional
import ExtendibilityPaper.Quantum.TameNearbyCoreReadout
import ExtendibilityPaper.Quantum.TameWidthSubsetReadout

/-! The actual nearby comparison and its retained reverse recover the
original admitted state. The deep readout equality is derived from the
same physical macro channels and the pair's literal inverse source maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyInverse
open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily
open Geometry.MicroRecipe
open TameMacroRecovery TameNearbyComparisonPair TameNearbyBidirectional
open TameCoreReadout TameNearbyCoreReadout ImmersedConstraints FiniteSystem

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {hr : 0 < r} {hw : 8*r < R}

/-- The same protected macro cut identity restricts to any actual subset
of the protected cut, with all spectator correlations retained. -/
theorem macroCore_restrict {p : Point b R}
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p Ψ)
    {D : Set (Completion b (8*r))} (hD : D ⊆ cut p (8*r) (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p)) :
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans (cut_mono p (8*r) (by linarith : -3*r ≤ 3*r)))).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) =
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans ((cut_mono p (8*r) (by linarith : -3*r ≤ -2*r)).trans
        (TameMacroWitnessReadout.deep_subset_visible p hr)))).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) hw p).ancilla A).mapState ρ) := by
  let s := workingSource H p (8*r) (by linarith) hw
  have h := congrArg (((s.restriction hD).ancilla A).mapState)
    (hΨ (-3*r) le_rfl A ρ)
  change ((s.restriction hD).ancilla A).mapState
      (((s.restriction (cut_mono p (8*r) (by linarith : -3*r ≤ 3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ)) =
    ((s.restriction hD).ancilla A).mapState
      (((TameMacroWitnessReadout.coreReadout p hr hw le_rfl).ancilla A).mapState ρ) at h
  rw [TameMacroWitnessReadout.coreReadout,QChannel.mapState_ancilla_comp] at h
  rw [s.restriction_trans_ancilla, s.restriction_trans_ancilla] at h
  exact h

theorem inverseFour_deep_subset (P : Pair H p q hr hw) :
    P.inverseFour.map '' (original b (3*r) '' deepOriginal p.collar (5*r)) ⊆
      original b (4*r) '' deepOriginal q.collar (3*r) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy,heq⟩ := P.deep_cover ⟨x,hx,rfl⟩
  have hinv : P.inverseFour.map (original b (3*r) x) = y := by
    apply P.forward.injective
    rw [P.forward_inverse]
    exact heq.symm
  rwa [hinv]

theorem inverseFour_deep_visible (P : Pair H p q hr hw) :
    P.inverseFour.map '' (original b (3*r) '' deepOriginal p.collar (5*r)) ⊆
      visibleRegion b (4*r) :=
  (inverseFour_deep_subset P).trans (original_image_subset_visible _ _)

theorem backward_deep_subset (P : Pair H p q hr hw) :
    P.backward.map '' (original b (3*r) '' deepOriginal p.collar (5*r)) ⊆
      cut q (8*r) (-3*r) := by
  have hcut : cut q (8*r) (-3*r) = original b (8*r) '' deepOriginal q.collar (3*r) := by
    simpa only [neg_mul] using cut_eq_original_image q (8*r) (3*r)
      (by linarith) hw (by linarith) (by linarith)
  rw [hcut]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,heq⟩ := inverseFour_deep_subset P ⟨z,hz,rfl⟩
  rw [P.backward_factor,← heq]
  exact ⟨x,hx,rfl⟩

set_option maxHeartbeats 1600000 in
/-- Equality on the deep original core is a consequence of the actual
source inverse and the retained macro identities, for every joint input. -/
theorem coreReadout_backward_forward (P : Pair H p q hr hw) (C : Channels P)
    (hp : MacroCore.{u,v,w,uA} p C.macroForward)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p)) :
    ((TameCoreReadout.coreReadout p (5*r)).ancilla A).mapState
      ((C.backward.ancilla A).mapState ((C.forward.ancilla A).mapState ρ)) =
    ((TameCoreReadout.coreReadout p (5*r)).ancilla A).mapState ρ := by
  let K := deepOriginal p.collar (5*r)
  let I := original b (3*r) '' K
  let sp := workingSource H p (8*r) (by linarith) hw
  let sq := workingSource H q (8*r) (by linarith) hw
  let sp₃ := workingSource H p (3*r) (by linarith) (by linarith : 3*r<R)
  let sq₄ := workingSource H q (4*r) (by linarith) (by linarith : 4*r<R)
  let wp := widthEmbedding (H := H) (by linarith : 0≤3*r) (by linarith : 3*r<R)
    (by linarith : 0≤8*r) hw p (by linarith : 3*r≤8*r)
  let wq := widthEmbedding (H := H) (by linarith : 0≤4*r) (by linarith : 4*r<R)
    (by linarith : 0≤8*r) hw q (by linarith : 4*r≤8*r)
  let o := originalEmbedding (H := H) (3*r) (by linarith) (by linarith : 3*r<R) p
  let ρF := (C.forward.ancilla A).mapState ρ
  let σp := (C.macroForward.ancilla A).mapState ρ
  let σq := (C.macroBackward.ancilla A).mapState ρF
  have hI : I ⊆ visibleRegion b (3*r) := original_image_subset_visible _ _
  have hJ : P.inverseFour.map '' I ⊆ visibleRegion b (4*r) := inverseFour_deep_visible P
  have hB : P.backward.map '' I ⊆ cut q (8*r) (-3*r) := backward_deep_subset P
  have hBcomp : ∀ x ∈ I, wq.map (P.inverseFour.map x) = P.backward.map x :=
    fun x _ => (P.backward_factor x).symm
  have hJcore : wq.map '' (P.inverseFour.map '' I) ⊆ cut q (8*r) (-3*r) := by
    rw [SourceEmbedding.image_image_of_compOn P.inverseFour wq P.backward I hBcomp]
    exact hB
  have hPcore : wp.map '' I ⊆ cut p (8*r) (-3*r) := by
    have heq : wp.map '' I = original b (8*r) '' K := by
      rw [Set.image_image]
      rfl
    rw [heq,deep_original_image p hr hw]
    exact cut_mono p (8*r) (by linarith)
  have hQV : cut q (8*r) (-3*r) ⊆ visibleRegion b (8*r) :=
    (cut_mono q (8*r) (by linarith : -3*r≤ -2*r)).trans
      (TameMacroWitnessReadout.deep_subset_visible q hr)
  have hPV : cut p (8*r) (-3*r) ⊆ visibleRegion b (8*r) :=
    (cut_mono p (8*r) (by linarith : -3*r≤ -2*r)).trans
      (TameMacroWitnessReadout.deep_subset_visible p hr)
  have hQH : cut q (8*r) (-3*r) ⊆ cut q (8*r) (3*r) := cut_mono q _ (by linarith)
  have hPH : cut p (8*r) (-3*r) ⊆ cut p (8*r) (3*r) := cut_mono p _ (by linarith)
  have hF : P.forward.map '' visibleRegion b (4*r) ⊆ cut p (8*r) (3*r) :=
    TameNearbyWitnessRestriction.visible_subset_host P.forward hr P.forward_witness
  have hBackward : P.backward.map '' visibleRegion b (3*r) ⊆ cut q (8*r) (3*r) :=
    TameNearbyWitnessRestriction.visible_subset_host P.backward hr P.backward_witness
  have hfcoord : ((fromOriginal (4*r) (by linarith) (by linarith : 4*r<R) q).ancilla A).mapState ρF =
      ((P.forward.fromTarget (visibleRegion b (4*r))).ancilla A).mapState
        (((sp.restriction hF).ancilla A).mapState σp) := by
    change ((fromOriginal (4*r) (by linarith) (by linarith : 4*r<R) q).ancilla A).mapState
      (((toOriginal (4*r) (by linarith) (by linarith : 4*r<R) q).ancilla A).mapState
        (((P.forward.fromTarget (visibleRegion b (4*r))).ancilla A).mapState
          (((sp.restriction hF).ancilla A).mapState σp))) = _
    exact fromOriginal_toOriginal_ancilla _ _ _ A q _
  have hback : ((P.backward.fromTarget I).ancilla A).mapState
      (((sq.restriction (hB.trans hQH)).ancilla A).mapState σq) =
      ((wp.fromTarget I).ancilla A).mapState
        (((sp.restriction (hPcore.trans hPH)).ancilla A).mapState σp) := by
    calc
      _ = ((P.inverseFour.fromTarget I).ancilla A).mapState
          (((wq.fromTarget (P.inverseFour.map '' I)).ancilla A).mapState
            (((sq.restriction (hJcore.trans hQH)).ancilla A).mapState σq)) := by
        apply QState.ext
        exact (SourceEmbedding.fromTarget_compOn_ancilla P.inverseFour wq P.backward
          I (cut q (8*r) (3*r)) hBcomp (hJcore.trans hQH) (hB.trans hQH) A σq.val).symm
      _ = ((P.inverseFour.fromTarget I).ancilla A).mapState
          (((wq.fromTarget (P.inverseFour.map '' I)).ancilla A).mapState
            (((sq.restriction (hJcore.trans hQV)).ancilla A).mapState
              (((fromOriginal (8*r) (by linarith) hw q).ancilla A).mapState ρF))) := by
        rw [macroCore_restrict C.macroBackward hq hJcore A ρF]
      _ = ((P.inverseFour.fromTarget I).ancilla A).mapState
          (((sq₄.restriction hJ).ancilla A).mapState
            (((fromOriginal (4*r) (by linarith) (by linarith : 4*r<R) q).ancilla A).mapState ρF)) := by
        rw [widthSubsetReadout_fromOriginal_ancilla_state]
      _ = ((P.inverseFour.fromTarget I).ancilla A).mapState
          (((sq₄.restriction hJ).ancilla A).mapState
            (((P.forward.fromTarget (visibleRegion b (4*r))).ancilla A).mapState
              (((sp.restriction hF).ancilla A).mapState σp))) := by rw [hfcoord]
      _ = _ := by
        apply QState.ext
        exact SourceEmbedding.restriction_fromTarget_compOn_ancilla
          P.inverseFour P.forward wp I (visibleRegion b (4*r)) (cut p (8*r) (3*r))
          (fun x _ => P.forward_inverse x) hJ hF (hPcore.trans hPH) A σp.val
  have hfinal : ((wp.fromTarget I).ancilla A).mapState
      (((sp.restriction (hPcore.trans hPH)).ancilla A).mapState σp) =
      ((sp₃.restriction hI).ancilla A).mapState
        (((fromOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState ρ) := by
    rw [macroCore_restrict C.macroForward hp hPcore A ρ]
    exact widthSubsetReadout_fromOriginal_ancilla_state _ _ _ _ p _ I hI (hPcore.trans hPV) A ρ
  have hread := originalSubsetReadout_channel_ancilla_state P.backward hBackward K A σq
  change ((originalSubsetReadout p K).ancilla A).mapState
      ((C.backward.ancilla A).mapState ρF) =
    ((o.fromTarget K).ancilla A).mapState
      (((P.backward.fromTarget I).ancilla A).mapState
        (((sq.restriction (hB.trans hQH)).ancilla A).mapState σq)) at hread
  change ((originalSubsetReadout p K).ancilla A).mapState
    ((C.backward.ancilla A).mapState ρF) = ((originalSubsetReadout p K).ancilla A).mapState ρ
  rw [hread,hback,hfinal]
  exact (QState.ext (originalSubsetReadout_toOriginal_ancilla p (3*r)
    (by linarith) (by linarith) K A
    (((fromOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState ρ).val)).symm.trans
      (congrArg ((originalSubsetReadout p K).ancilla A).mapState
        (toOriginal_fromOriginal_ancilla _ _ _ A p ρ))

/-- On the admitted information convex, equality of the derived deep
readouts gives the actual backward-after-forward inverse law. -/
theorem backward_forward (P : Pair H p q hr hw) (C : Channels P)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    {micro : ℝ} (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (hp : MacroCore.{u,v,w,uA} p C.macroForward)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hpres : PreservesA.{u,v,w,uA} data hrR C)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ statesA data hr hw hrR p A) :
    (C.backward.ancilla A).mapState ((C.forward.ancilla A).mapState ρ) = ρ := by
  apply coreReadout_injOn_stateSetWithAncilla p data hr hscale hmicro hmicroMax hbuffer hdata A
    ((hpres A).2 ((hpres A).1 hρ)) hρ
  exact coreReadout_backward_forward P C hp hq A ρ

/-- The manuscript scale package discharges precisely the reconstruction
bounds; the physical channels remain the retained choices in `C`. -/
theorem backward_forward_of_mainScales (P : Pair H p q hr hw) (C : Channels P)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    {micro : ℝ} (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (hp : MacroCore.{u,v,w,uA} p C.macroForward)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hpres : PreservesA.{u,v,w,uA} data hrR C)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ statesA data hr hw hrR p A) :
    (C.backward.ancilla A).mapState ((C.forward.ancilla A).mapState ρ) = ρ :=
  backward_forward P C data hrR (MainScales.reconstruction_bound hr hscale)
    hmicro (MainScales.microscopic_bound hsmall) hbuffer hdata hp hq hpres A ρ hρ

end ExtendibilityPaper.TameNearbyInverse

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyInverse.macroCore_restrict,
      ``ExtendibilityPaper.TameNearbyInverse.inverseFour_deep_subset,
      ``ExtendibilityPaper.TameNearbyInverse.backward_deep_subset,
      ``ExtendibilityPaper.TameNearbyInverse.coreReadout_backward_forward,
      ``ExtendibilityPaper.TameNearbyInverse.backward_forward,
      ``ExtendibilityPaper.TameNearbyInverse.backward_forward_of_mainScales] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
