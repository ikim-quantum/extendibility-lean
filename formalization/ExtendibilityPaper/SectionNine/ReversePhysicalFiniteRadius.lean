import ExtendibilityPaper.SectionNine.ReversePhysicalBridgeVacuum
import ExtendibilityPaper.Quantum.BallFiniteSource

/-! Restrict the data-ball radius of the original positive bridge witness
on the finite guarded domain while keeping every branch test. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ImmersedConstraints Set Metric
variable {E P : Type*} [MetricSpace E] [ProperSpace E] [TopologicalSpace P] [CompactSpace P]
  {H : AmbientSpinSystem E} (s : Source H P) {D : Set E} (hD : Bornology.IsBounded D)
  (σ : H.RegionState D hD) {R Q r : ℝ}
theorem consistent_on_buffered_radius (hr : 0<r) (hrQ : r≤Q) (hQR : Q≤R)
    (buffer : ∀x,ball (s.map x) R⊆D) {W : Set P} {η : s.RegionState W}
    (h : IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hD σ) W r (hrQ.trans hQR) η) :
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=Q) hD σ) W r hrQ η := by
  intro q
  have h0 : q.center∈ball q.center r := mem_ball_self hr
  have hc := buffer (q.branch.section ⟨q.center,h0⟩)
  rw [q.branch.right_inverse] at hc
  let old : ReferenceQuery s D W R r := ⟨q.center,q.branch,q.patch_subset,hc⟩
  apply (h old).trans
  change q.branch.reference _ _ _ = q.branch.reference _ _ _
  apply congrArg q.branch.fromPhysical.mapState
  simp only [BallDataOn.reference,BallDataOn.regionReference,BallDataOn.ofFiniteState,AmbientSpinSystem.restriction_trans]

theorem separate_on_buffered_radius (hr : 0<r) (hrQ : r≤Q) (hQR : Q≤R)
    (buffer : ∀x,ball (s.map x) R⊆D) {V W L T : Set P} (hv : V⊆W) (hl : L⊆V) (ht : T⊆V) (τ : s.State) :
    SigmaSeparate s (BallDataOn.ofFiniteState (R:=R) hD σ) hv (hrQ.trans hQR) hl ht τ ⊆
      SigmaSeparate s (BallDataOn.ofFiniteState (R:=Q) hD σ) hv hrQ hl ht τ := by
  rintro _ ⟨⟨η,hη,he⟩,hL,hT⟩
  exact ⟨⟨η,consistent_on_buffered_radius s hD σ hr hrQ hQR buffer hη,he⟩,hL,hT⟩
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.separate_on_buffered_radius do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
