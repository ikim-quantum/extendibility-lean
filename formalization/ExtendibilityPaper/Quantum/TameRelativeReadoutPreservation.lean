import ExtendibilityPaper.Quantum.TameRelativeStateFamily
import ExtendibilityPaper.Quantum.TameNearbyFixedReadout
import ExtendibilityPaper.Quantum.TameSelectedNearbyChannel
import ExtendibilityPaper.Geometry.ClosedFixedNormalCollarStationary
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-! Exact conservation of full closed reference-collar marginals by the
retained selected macro channel and its actual nearby source readout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameRelativeReadoutPreservation
open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily
open ImmersedConstraints TameCoreReadout TameNearbyCoreReadout
open TameSelectedMacroRecovery TameSelectedNearbyChannel
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {r : ℝ} {hr : 0 < r} {hw : 8*r < R}

/-- The literal marginal of any subset of the protected selected cut is
unchanged, including correlations with every spectator. -/
theorem macroCore_restrict {p : Point b R} {K : Set N}
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p K Ψ)
    {D : Set (Completion b (8*r))} (hD : D ⊆ cut p (8*r) K (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans (cut_mono p (8*r) K (by linarith : -3*r ≤ 3*r)))).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) =
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans (cut_subset_visible p (by linarith) K (by linarith : -3*r ≤ 0)))).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) hw p).ancilla A).mapState ρ) := by
  let s := workingSource H p (8*r) (by linarith) hw
  have h := congrArg (((s.restriction hD).ancilla A).mapState)
    (hΨ (-3*r) le_rfl A ρ)
  change ((s.restriction hD).ancilla A).mapState
      (((s.restriction (cut_mono p (8*r) K (by linarith : -3*r ≤ 3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ)) =
    ((s.restriction hD).ancilla A).mapState
      (((coreReadout p K hr hw le_rfl).ancilla A).mapState ρ) at h
  rw [TameSelectedNearbyChannel.coreReadout,TameSelectedMacroWitnessReadout.deepReadout,QChannel.mapState_ancilla_comp] at h
  rw [s.restriction_trans_ancilla,s.restriction_trans_ancilla] at h
  exact h

theorem originalSubsetReadout_macro {p : Point b R} {K : Set N}
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p K Ψ) (J : Set M)
    (hJ : original b (8*r) '' J ⊆ cut p (8*r) K (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((originalSubsetReadout p J).ancilla A).mapState
      (((TameNearbyFixedReadout.originalHostReadout
        (visible_subset_cut p (by linarith) K (by linarith : 0 ≤ 3*r))).ancilla A).mapState
          ((Ψ.ancilla A).mapState ρ)) =
    ((originalSubsetReadout p J).ancilla A).mapState ρ := by
  have h := congrArg
    ((((originalEmbedding (H:=H) (8*r) (by linarith) hw p).fromTarget J).ancilla A).mapState)
    (macroCore_restrict Ψ hΨ hJ A ρ)
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  have hh := congrArg QState.val h
  have hv := TameNearbyFixedReadout.originalSubsetReadout_originalHostReadout
    (H:=H) J (visible_subset_cut p (by linarith) K (by linarith : 0 ≤ 3*r))
    (Matrix.bipartiteBlock (((Ψ.ancilla A).mapState ρ).val) i j)
  have hv' := originalSubsetReadout_toTarget p (8*r) (by linarith) hw J
    (Matrix.bipartiteBlock ρ.val i j)
  have hvalue := congrFun (congrFun hh (i,x)) (j,y)
  change (((originalEmbedding (H:=H) (8*r) (by linarith) hw p).fromTarget J).toLinearMap
    (((workingSource H p (8*r) (by linarith) hw).restriction (hJ.trans (cut_mono p (8*r) K (by linarith : -3*r ≤ 3*r)))).toLinearMap
      (Matrix.bipartiteBlock (((Ψ.ancilla A).mapState ρ).val) i j))) x y =
    (((originalEmbedding (H:=H) (8*r) (by linarith) hw p).fromTarget J).toLinearMap
      (((workingSource H p (8*r) (by linarith) hw).restriction (original_image_subset_visible (8*r) J)).toLinearMap
        ((fromOriginal (8*r) (by linarith) hw p).toLinearMap
          (Matrix.bipartiteBlock ρ.val i j)))) x y at hvalue
  rw [hv',(originalEmbedding (H:=H) (8*r) (by linarith) hw p).fromTarget_toTarget] at hvalue
  exact (congrFun (congrFun hv x) y).trans hvalue

/-- Exact covariance of a protected original subset after the actual
selected nearby channel, for all joint input states. -/
theorem coordinates_channel {p q : Point b R} {K : Set N}
    {c : ℝ} {hc : 0 ≤ c} {hcR : c < R}
    (e : SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p (8*r) (by linarith) hw))
    (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ cut p (8*r) K (3*r))
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p K Ψ) (Jq Jp : Set M)
    (himage : e.map '' (original b c '' Jq) = original b (8*r) '' Jp)
    (hJ : original b (8*r) '' Jp ⊆ cut p (8*r) K (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((TameNearbyFixedReadout.coordinates e Jq Jp himage).ancilla A).mapState
      (((originalSubsetReadout q Jq).ancilla A).mapState
        (((channel e hW Ψ).ancilla A).mapState ρ)) =
      ((originalSubsetReadout p Jp).ancilla A).mapState ρ := by
  rw [channel,QChannel.mapState_ancilla_comp]
  rw [TameNearbyFixedReadout.originalSubsetReadout_channel_ancilla_state e Jq Jp himage
    (TameSelectedWitnessRestriction.visible_subset_host e K hW)
    (visible_subset_cut p (by linarith) K (by linarith : 0 ≤ 3*r))]
  exact originalSubsetReadout_macro Ψ hΨ Jp hJ A ρ

/-- The full closed collar is protected by the actual selected deep cut. -/
theorem collar_subset_cut {fixed : Set N} (F : TameRelative.Reference b R fixed)
    (p : TameRelative.Region F) (hr : 0 < r) (hw : 8*r < R) :
    original b (8*r) '' (TameRelative.Region.collar F p).region ⊆
      cut p.val (8*r) fixed (-3*r) := by
  have hdeep := TameRelative.Region.collar_subset_selectedDeep F p (3*r) (by linarith)
  have heq : cut p.val (8*r) fixed (-3*r) =
      original b (8*r) '' selectedDeepOriginal p.val.collar fixed (3*r) := by
    generalize hp : p.val = q
    rcases q with ⟨f,h,n,hR,hcurv,hu⟩
    cases h
    simpa only [cut,Point.collar,neg_mul] using selectedCut_neg_eq_original_image hu.some (8*r) (8*r) (3*r)
      (by linarith) (by linarith) (by linarith) hw fixed
  rw [heq]
  exact image_mono hdeep

/-- Relative parameters have identical boundary positions and normals.
Boundary stationarity of a genuine physical lift therefore fixes its full
closed collar parameterization. -/
theorem closed_parameter_preserved {fixed : Set N}
    (F : TameRelative.Reference b R fixed) (p q : TameRelative.Region F)
    {a c : ℝ} (ha : 0 ≤ a) (haR : a < R)
    (E : Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ x, p.val.completedMap a (E x) = q.val.completedMap c x)
    (hboundary : ∀ n ∈ fixed,
      E (original b c (b.inclusion n)) = original b a (b.inclusion n))
    (z : fixed × Icc (0 : ℝ) R) :
    E (original b c ((TameRelative.Region.collar F q).map z)) =
      original b a ((TameRelative.Region.collar F p).map z) :=
  p.val.completed_lift_stationary_closed_collar q.val a c ha haR E hE hphysical
    (TameRelative.Region.collar F p) (TameRelative.Region.collar F q) z.1
    (hboundary z.1.val z.1.property)
    ((TameRelative.Region.boundary_eq F q z.1.val z.1.property).trans
      (TameRelative.Region.boundary_eq F p z.1.val z.1.property).symm)
    ((TameRelative.Region.normal_eq F q z.1.val z.1.property).trans
      (TameRelative.Region.normal_eq F p z.1.val z.1.property).symm) z.2

/-- Conservation of the canonical full closed reference-collar density,
including every correlated spectator, by the same selected macro choice. -/
theorem reference_readout_channel {fixed : Set N}
    (F : TameRelative.Reference b R fixed) (p q : TameRelative.Region F)
    {c : ℝ} {hc : 0 ≤ c} {hcR : c < R}
    (e : SourceEmbedding (workingSource H q.val c hc hcR)
      (workingSource H p.val (8*r) (by linarith) hw))
    (hW : e.map '' selectedWitnessRegion b c fixed (2*r) ⊆ cut p.val (8*r) fixed (3*r))
    (hparameter : ∀ z : fixed × Icc (0 : ℝ) R,
      e.map (original b c ((TameRelative.Region.collar F q).map z)) =
        original b (8*r) ((TameRelative.Region.collar F p).map z))
    (Ψ : QChannel (OriginalBasis (H:=H) p.val) (Host (H:=H) p.val fixed hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p.val fixed Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p.val)) :
    ((TameRelativeStateFamily.readout H F q).ancilla A).mapState
      (((channel e hW Ψ).ancilla A).mapState ρ) =
    ((TameRelativeStateFamily.readout H F p).ancilla A).mapState ρ := by
  let himage := TameRelativeStateFamily.embedded_collar_image H F e hparameter
  have h := congrArg (((TameRelativeStateFamily.coordinates H F p).ancilla A).mapState)
    (coordinates_channel e hW Ψ hΨ (TameRelative.Region.collar F q).region
      (TameRelative.Region.collar F p).region himage (collar_subset_cut F p hr hw) A ρ)
  rw [TameRelativeStateFamily.coordinates_nearby_ancilla_state H F e hparameter himage] at h
  simpa only [TameRelativeStateFamily.readout,QChannel.mapState_ancilla_comp] using h

end ExtendibilityPaper.TameRelativeReadoutPreservation

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.macroCore_restrict,
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.originalSubsetReadout_macro,
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.coordinates_channel,
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.collar_subset_cut,
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.closed_parameter_preserved,
      ``ExtendibilityPaper.TameRelativeReadoutPreservation.reference_readout_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
