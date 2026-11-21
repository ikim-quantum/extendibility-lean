import ExtendibilityPaper.Quantum.CommonWitness

/-! Convexity passes from admitted positive witnesses to their visible states. -/

noncomputable section
namespace ExtendibilityPaper
variable {W A : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]

theorem visibleStates_convex (S : StateSet W) (readout : QChannel W A)
    (hS : S.IsConvex) : (visibleStates S readout).IsConvex := by
  have he : QState.val '' visibleStates S readout =
      (readout.toLinearMap.restrictScalars ℝ) '' (QState.val '' S) := by
    ext M
    constructor
    · rintro ⟨ρ, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ.val, ⟨σ, hσ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨readout.mapState σ, ⟨σ, hσ, rfl⟩, rfl⟩
  unfold StateSet.IsConvex
  rw [he]
  exact hS.linear_image (readout.toLinearMap.restrictScalars ℝ)

end ExtendibilityPaper
