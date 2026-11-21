import ExtendibilityPaper.Geometry.SmoothLevelNormal

/-! Local equality of actual scalar defining functions determines their
normalized normals and all first normal derivatives. No regularity or normal
identification is assumed; the definitions also agree at singular points. -/
noncomputable section
open Filter Topology
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → ℝ} {x : E}

theorem scalarGradient_eq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    scalarGradient f x = scalarGradient g x := by
  simp only [scalarGradient,h.fderiv_eq]

theorem normal_eq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    normal f x = normal g x := by
  rw [normal,normal,scalarGradient_eq_of_eventuallyEq h]

theorem normal_eventuallyEq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    normal f =ᶠ[𝓝 x] normal g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact normal_eq_of_eventuallyEq hy

theorem fderiv_normal_eq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    fderiv ℝ (normal f) x = fderiv ℝ (normal g) x :=
  (normal_eventuallyEq_of_eventuallyEq h).fderiv_eq

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.scalarGradient_eq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_eq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_eventuallyEq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_eq_of_eventuallyEq] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
