import ExtendibilityPaper.MainManuscriptLargeScale
import ExtendibilityPaper.MainManuscriptFrontend
import ExtendibilityPaper.Quantum.ProductStateExtendible

/-!
# Non-vacuity of the manuscript microscopic hypotheses

The all-`|0⟩` product state satisfies every manuscript-form microscopic
extendibility hypothesis, for every abstract degree, spin system and pair of
scales. Together with `SphereDegree.nullhomotopyIndicator`, this shows the
manuscript-form main theorems are not vacuous.
-/

namespace ExtendibilityPaper.ManuscriptNonVacuity
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe

universe u

/-- The global hypothesis of T9–T11 holds for the zero product state. -/
theorem zeroState_manuscriptMicroExtendible {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (micro r : ℝ) :
    ManuscriptLargeScale.ManuscriptMicroExtendible D H (GlobalSource.zeroState H) micro r :=
  GlobalSource.zeroState_isExtendible _

/-- The ball-data hypothesis of T1–T3, T8, T15–T17 holds for the zero product state. -/
theorem zeroState_manuscriptReferenceExtendible {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) (R : ℝ) (U : Set (Ambient (n+1)))
    (micro r : ℝ) :
    Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U := U) (R := R) (GlobalSource.zeroState H))
      (manuscriptConfigurations n D micro r) :=
  GlobalSource.zeroState_isReferenceExtendible R U _

/-- The finite-source hypothesis of T12–T14 holds for the zero product state. -/
theorem zeroState_manuscriptFiniteExtendible {n : ℕ} (D : SphereDegree (Ambient (n+1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1))) {V : Set (Ambient (n+1))}
    (hV : Bornology.IsBounded V) (micro r : ℝ) :
    FiniteSource.IsExtendible hV ((GlobalSource.zeroState H).state (H.regionSites V hV))
      (manuscriptConfigurations n D micro r) :=
  GlobalSource.zeroState_finiteSource_isExtendible hV _

end ExtendibilityPaper.ManuscriptNonVacuity
