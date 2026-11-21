import ExtendibilityPaper.SectionNine.ReverseBrouwer
import ExtendibilityPaper.SectionNine.ReverseEmptyCore
import ExtendibilityPaper.SectionNine.ReverseScaledStandard

/-! At large target thickness the forward and reverse conclusions for
degree-defined configurations hold at every target radius. Beyond half
the target radius the spectator in the reverse channel is trivial. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReverseBrouwer
open ExtendibilityPaper.Geometry FiniteSystem Metric Set
universe u
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+2))} {σ : GlobalState H.siteBasis}
  {micro r a R : ℝ}

/-- Every manuscript configuration at thickness above the
dimension-dependent threshold is both forward and reverse extendible. -/
theorem forward_and_reverse_every_radius
    (hm : 0 < micro) (hr : 0 < r) (hs : micro ≤ (MainScales.constants (n+2)).microscopic * r)
    (large : scaleThreshold n * r ≤ a)
    (ext : BrouwerFrontend.MicroExtendible (n:=n+1) H σ micro r)
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    BrouwerFrontend.MicroExtendible (n:=n+1) H σ a R ∧ MicroReverseExtendible (n:=n+1) H σ a R := by
  by_cases half : a ≤ R/2
  · exact forward_and_reverse_of_thickness (ReversePhysical.certifiedSourcesPresented n)
      hm hr hs large half ext D dim
  · have forward : MainLargerMicroScales.C (n+2) * r ≤ a :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans large
    refine ⟨BrouwerLargerMicroRecovery.larger_micro_of_thickness hm hr hs forward ext,?_⟩
    intro q hq hbound
    rw [BrouwerFrontend.configurations_eq] at hq
    obtain ⟨p,rfl⟩ := hq
    exact pair_reverse_of_half_radius_lt p (lt_of_not_ge half) H hbound σ

end ExtendibilityPaper.SectionNine.ReverseBrouwer

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReverseBrouwer.forward_and_reverse_every_radius do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in arbitrary-radius reverse recovery"
