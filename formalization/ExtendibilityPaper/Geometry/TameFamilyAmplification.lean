import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! # One physical dilation for an entire tame family

This implements the middle, scaled family in manuscript
`rmk:scale-homotopy`. A genuine positive uniform input radius is explicit.
Neither its existence for an arbitrary raw smooth family nor stationarity
of an outer boundary is assumed to follow from this lemma.
-/
noncomputable section
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

/-- A factor at least one which amplifies radius R to at least Q. -/
def amplifyFactor (R Q : ℝ) : ℝ := max 1 (Q / R)

theorem one_le_amplifyFactor (R Q : ℝ) : 1 ≤ amplifyFactor R Q := le_max_left _ _

theorem amplifyFactor_pos (R Q : ℝ) : 0 < amplifyFactor R Q :=
  zero_lt_one.trans_le (one_le_amplifyFactor R Q)

theorem le_amplifyFactor_mul {R : ℝ} (hR : 0 < R) (Q : ℝ) :
    Q ≤ amplifyFactor R Q * R := by
  exact (div_le_iff₀ hR).mp (le_max_right 1 (Q / R))

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- One explicit dilation, followed by a genuine collar restriction. -/
def amplifyTo (hR : 0 < R) (Q : ℝ) (hQ : 0 < Q) (p : Point b R) : Point b Q :=
  (similarity 0 (amplifyFactor R Q) (amplifyFactor_pos R Q)
    (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale hQ
      (le_amplifyFactor_mul hR Q)

@[simp] theorem amplifyTo_map (hR : 0 < R) (Q : ℝ) (hQ : 0 < Q)
    (p : Point b R) (x : M) :
    (amplifyTo hR Q hQ p).f.map x = amplifyFactor R Q • p.f.map x := by
  simp [amplifyTo, restrictScale, similarity, ImmersedRegion.similarity_map]

@[simp] theorem amplifyTo_normal (hR : 0 < R) (Q : ℝ) (hQ : 0 < Q)
    (p : Point b R) (x : N) :
    (amplifyTo hR Q hQ p).normal.map x = p.normal.map x := rfl

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]

/-- The C¹ topology observes the physical maps, not the collar radius. -/
theorem continuous_restrictScale {Q : ℝ} (hQ : 0 < Q) (hQR : Q ≤ R) :
    Continuous (fun p : Point b R => p.restrictScale hQ hQR) := by
  apply continuous_induced_rng.mpr
  exact continuous_encode

theorem continuous_amplifyTo (hR : 0 < R) (Q : ℝ) (hQ : 0 < Q) :
    Continuous (amplifyTo (b := b) hR Q hQ) :=
  (continuous_restrictScale hQ (le_amplifyFactor_mul hR Q)).comp
    (continuous_similarity 0 (amplifyFactor R Q) (amplifyFactor_pos R Q)
      (LinearIsometryEquiv.refl ℝ (Ambient d)))

/-- The same fixed factor works simultaneously for every member of a
continuous family, at the prescribed larger control radius. -/
theorem exists_amplified_family {P : Type*} [TopologicalSpace P]
    (hR : 0 < R) (Q : ℝ) (hQ : 0 < Q) (p : P → Point b R) (hp : Continuous p) :
    ∃ q : P → Point b Q, Continuous q ∧
      (∀ t x, (q t).f.map x = amplifyFactor R Q • (p t).f.map x) ∧
      (∀ t x, (q t).normal.map x = (p t).normal.map x) :=
  ⟨fun t => amplifyTo hR Q hQ (p t), (continuous_amplifyTo hR Q hQ).comp hp,
    fun t x => amplifyTo_map hR Q hQ (p t) x,
    fun t x => amplifyTo_normal hR Q hQ (p t) x⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.le_amplifyFactor_mul,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_restrictScale,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_amplifyTo,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_amplified_family] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
