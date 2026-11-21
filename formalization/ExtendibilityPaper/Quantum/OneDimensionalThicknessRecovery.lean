import ExtendibilityPaper.Quantum.OneDimensionalRecovery

/-! # A final-thickness threshold in physical dimension one

The threshold is the dimension-only constant one. No upper bound on the
new reference radius is required, and the global state is unchanged.
-/
noncomputable section
namespace ExtendibilityPaper.OneDimensionalRecovery
open Geometry
universe u
variable {H : AmbientSpinSystem.{0,u} (Ambient 1)}
variable {σ : GlobalState H.siteBasis} {micro r a R : ℝ}

/-- At the common microscopic constant, a target thickness at least the
old reference radius suffices for every concrete one-dimensional recipe. -/
theorem larger_micro_of_thickness (hmicro : 0<micro) (hr : 0<r)
    (hsmall : micro≤(MainScales.constants 1).microscopic*r)
    (hthickness : r≤a) (hσ : MicroExtendible H σ micro r) :
    MicroExtendible H σ a R := by
  have hquarter := mul_le_mul_of_nonneg_right common_microscopic_le_quarter hr.le
  have hmr : micro≤r/4 := by linarith
  exact larger_micro hmicro (by linarith) (by linarith) hσ

end ExtendibilityPaper.OneDimensionalRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.OneDimensionalRecovery.larger_micro_of_thickness] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
