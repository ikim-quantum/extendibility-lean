import ExtendibilityPaper.Quantum.BallDataRadius
import ExtendibilityPaper.Quantum.RoundBallStateFamily

/-! Shrinking everywhere-defined data preserves every original reference
test on an arbitrary immersed source. No global positive state is assumed. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {R Q r : ℝ} (data : BallData H R)

theorem BallSection.reference_restrictRadius {center : E}
    (b : BallSection s center r) (hQR : Q ≤ R) (hrQ : r ≤ Q)
    (hcQ : ball center Q ⊆ Set.univ) (hcR : ball center R ⊆ Set.univ) :
    b.reference (data.restrictRadius hQR) hrQ hcQ =
      b.reference data (hrQ.trans hQR) hcR :=
  congrArg b.fromPhysical.mapState (data.restrictRadius_reference hQR hrQ center hcQ)

/-- The complete reference query families impose exactly the same equations
before and after data-radius restriction. -/
theorem isConsistentOn_restrictRadius_iff (hQR : Q ≤ R) (hrQ : r ≤ Q)
    (W : Set P) (σ : s.RegionState W) :
    IsConsistentOn s (data.restrictRadius hQR) W r hrQ σ ↔
      IsConsistentOn s data W r (hrQ.trans hQR) σ := by
  constructor
  · intro h q
    let q' : ReferenceQuery s Set.univ W Q r :=
      ⟨q.center,q.branch,q.patch_subset,subset_univ _⟩
    exact (h q').trans (q.branch.reference_restrictRadius s data hQR hrQ _ _)
  · intro h q
    let q' : ReferenceQuery s Set.univ W R r :=
      ⟨q.center,q.branch,q.patch_subset,subset_univ _⟩
    exact (h q').trans (q.branch.reference_restrictRadius s data hQR hrQ _ _).symm

end ExtendibilityPaper.ImmersedConstraints

namespace ExtendibilityPaper.RoundBallStateFamily

open Geometry ImmersedConstraints
universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {R Q : ℝ}

theorem witnessSet_restrictRadius (data : BallData H R) (hQR : Q ≤ R)
    (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrQ : r ≤ Q) :
    witnessSet (data.restrictRadius hQR) center S r hr hrS hrQ =
      witnessSet data center S r hr hrS (hrQ.trans hQR) := by
  ext σ
  exact isConsistentOn_restrictRadius_iff _ data hQR hrQ _ σ

end ExtendibilityPaper.RoundBallStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrictRadius,
      ``ExtendibilityPaper.ImmersedConstraints.isConsistentOn_restrictRadius_iff,
      ``ExtendibilityPaper.RoundBallStateFamily.witnessSet_restrictRadius] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
