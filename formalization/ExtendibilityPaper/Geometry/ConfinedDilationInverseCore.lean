import ExtendibilityPaper.Geometry.ConfinedDilation

/-!
# The actual inverse of a confined dilation on its scaled core

The time-one inverse is the affine inverse on the whole closed scaled core.
On its interior this is an equality of germs, allowing derivatives of the
actual confined diffeomorphism to be computed from the affine formula.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ConfinedDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (c : E) {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s)

/-- This is the inverse of the same actual confined isotopy. -/
theorem isotopy_one_symm_core {z : E} (hz : dist z c ≤ s * A) :
    (isotopy c hA hs 1).symm z = c + s⁻¹ • (z - c) := by
  dsimp only [isotopy]
  change shrink c (s * A) _ _ _ z = _
  rw [shrink_core _ _ _ _ _ hz]
  simp only [CompactFiberShrinkIsotopy.factor_one]

theorem isotopy_one_eqOn_core :
    EqOn (isotopy c hA hs 1) (fun z => c + s • (z - c)) (closedBall c A) :=
  fun _ hz => isotopy_one_core c hA hs hz

theorem isotopy_one_symm_eqOn_scaledCore :
    EqOn (isotopy c hA hs 1).symm (fun z => c + s⁻¹ • (z - c))
      (closedBall c (s * A)) :=
  fun _ hz => isotopy_one_symm_core c hA hs hz

theorem isotopy_one_eventuallyEq_affine {z : E} (hz : dist z c < A) :
    (isotopy c hA hs 1 : E → E) =ᶠ[𝓝 z] (fun y => c + s • (y - c)) := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact isotopy_one_core c hA hs (le_of_lt hy)

theorem isotopy_one_symm_eventuallyEq_affine {z : E} (hz : dist z c < s * A) :
    ((isotopy c hA hs 1).symm : E → E) =ᶠ[𝓝 z]
      (fun y => c + s⁻¹ • (y - c)) := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact isotopy_one_symm_core c hA hs (le_of_lt hy)

theorem isotopy_one_core_dist_center {z : E} (hz : dist z c ≤ A) :
    dist (isotopy c hA hs 1 z) c = s * dist z c := by
  rw [isotopy_one_core c hA hs hz, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs), dist_eq_norm]

/-- At the image of any strict core point the actual inverse has the
affine inverse germ, with no assumption about its derivatives. -/
theorem isotopy_one_symm_eventuallyEq_at_core_image {z : E} (hz : dist z c < A) :
    ((isotopy c hA hs 1).symm : E → E) =ᶠ[𝓝 (isotopy c hA hs 1 z)]
      (fun y => c + s⁻¹ • (y - c)) := by
  apply isotopy_one_symm_eventuallyEq_affine c hA hs
  rw [isotopy_one_core_dist_center c hA hs hz.le]
  exact mul_lt_mul_of_pos_left hz (zero_lt_one.trans_le hs)

end ExtendibilityPaper.Geometry.ConfinedDilation

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_eqOn_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eqOn_scaledCore,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_eventuallyEq_affine,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eventuallyEq_affine,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_core_dist_center,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eventuallyEq_at_core_image] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
