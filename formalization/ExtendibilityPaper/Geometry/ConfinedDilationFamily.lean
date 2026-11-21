import ExtendibilityPaper.Geometry.ConfinedDilationLevelGeometry
import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

/-! # Actual compact families followed by one confined dilation

The scalar function of the composed ambient family is exactly the confined
level function. Joint smoothness and fixed outer collars follow from the
same actual maps, allowing the level estimates to pass to fixed-source
immersed regions without changing the geometric family.
-/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.ConfinedDilation
variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (H : P → E ≃ₘ[ℝ] E) (c : E) {A s : ℝ} (hA : 0<A) (hs : 1≤s)

def postcomposeFamily (t : P) : E ≃ₘ[ℝ] E :=
  (H t).trans (isotopy c hA hs 1)

@[simp] theorem postcomposeFamily_apply (t : P) (z : E) :
    postcomposeFamily H c hA hs t z=isotopy c hA hs 1 (H t z) := rfl

@[simp] theorem postcomposeFamily_symm_apply (t : P) (z : E) :
    (postcomposeFamily H c hA hs t).symm z=(H t).symm ((isotopy c hA hs 1).symm z) := rfl

theorem transportedFunction_postcomposeFamily (g : E→ℝ) (t : P) :
    SmoothDiffeomorphTransportedLevel.function (postcomposeFamily H c hA hs) g t=
      levelFunction c hA hs (SmoothDiffeomorphTransportedLevel.function H g t) := rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiff_postcomposeFamily
    (hH : ContDiff ℝ ∞ (fun p : P×E => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : P×E => postcomposeFamily H c hA hs p.1 p.2) :=
  (isotopy c hA hs 1).contMDiff.contDiff.comp hH

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem postcomposeFamily_fixed {K : Set P} {B L : ℝ}
    (hfix : ∀t∈K, ∀z, z∉ball c B → H t z=z)
    (hBL : B≤L) (hAL : 2*(s*A)≤L) (t : P) (ht : t∈K) {z : E}
    (hz : z∉ball c L) : postcomposeFamily H c hA hs t z=z := by
  have hd : L≤dist z c := not_lt.mp hz
  rw [postcomposeFamily_apply,hfix t ht z (not_lt.mpr (hBL.trans hd))]
  exact isotopy_exterior c hA hs 1 (hAL.trans hd)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The full closed outer collar remains pointwise fixed in this precise
composed family, even though its middle interior is amplified. -/
theorem postcomposeFamily_fixed_closedCollar {K : Set P} {B L Q : ℝ}
    (hfix : ∀t∈K, ∀z, z∉ball c B → H t z=z)
    (hBL : B≤L-Q) (hAL : 2*(s*A)≤L-Q) (t : P) (ht : t∈K) {z : E}
    (hz : L-Q≤dist z c) : postcomposeFamily H c hA hs t z=z :=
  postcomposeFamily_fixed H c hA hs hfix hBL hAL t ht (not_lt.mpr hz)

end ExtendibilityPaper.Geometry.ConfinedDilation

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_symm_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.transportedFunction_postcomposeFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_postcomposeFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_fixed,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_fixed_closedCollar] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
