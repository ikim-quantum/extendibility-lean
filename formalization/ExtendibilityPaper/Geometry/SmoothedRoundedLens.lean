import ExtendibilityPaper.Geometry.RoundedGraphLensRegularity
import ExtendibilityPaper.Geometry.NearIdentityDiskDefiningFunction
import ExtendibilityPaper.Geometry.SmoothedGraphEquatorReach

/-! # The actual rounded lens constructed from the raw microscopic sheets

The base, heights, side constraint and rounding are concrete functions of the
original half-Lipschitz sheet data. Smoothness, compactness, regularity and
exact preservation of the midpoint equator are conclusions. No certificate
for an already-rounded surface is assumed.
-/
noncomputable section
open Set Metric
open scoped ContDiff NNReal
namespace ExtendibilityPaper.Geometry

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

def smoothedLensSide : Ambient d → ℝ :=
  nearIdentityDiskDefiningFunction (smoothedSheetBase d ρ f)
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ (diskSheetBase_lipschitz_deviation hf))

theorem smoothedLensSide_contDiff : ContDiff ℝ ∞ (smoothedLensSide d ρ hρ f hf) :=
  nearIdentityDiskDefiningFunction_contDiff _
    (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf))

theorem smoothedLensSide_nonpos_iff (z : Ambient d) :
    smoothedLensSide d ρ hρ f hf z ≤ 0 ↔
      z ∈ smoothedSheetBase d ρ f '' closedBall (0:Ambient d) 1 :=
  nearIdentityDiskDefiningFunction_nonpos_iff _ z

theorem smoothedLensSide_zero_iff (z : Ambient d) :
    smoothedLensSide d ρ hρ f hf z = 0 ↔
      z ∈ smoothedSheetBase d ρ f '' sphere (0:Ambient d) 1 :=
  nearIdentityDiskDefiningFunction_zero_iff _ z

/-- The actual scalar defining function in the Euclidean product ambient. -/
def smoothedRoundedLensFunction (η b : ℝ) : WithLp 2 (Ambient d × ℝ) → ℝ :=
  roundedGraphLensFunction η b (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)

def smoothedRoundedLens (η b : ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p ≤ 0}

theorem smoothedRoundedLensFunction_contDiff (η b : ℝ) :
    ContDiff ℝ ∞ (smoothedRoundedLensFunction d ρ hρ f g hf hg η b) :=
  roundedGraphLensFunction_contDiff η b (smoothedLensSide_contDiff d ρ hρ f hf)
    (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1

variable {d ρ f g}

theorem smoothedRoundedLens_subset_thickened {η : ℝ} (hη : 0 < η) (b : ℝ) :
    smoothedRoundedLens d ρ hρ f g hf hg η b ⊆
      WithLp.toLp 2 '' thickenedSmoothedGraph ρ b f g hf hg := by
  intro p hp
  have hh := roundedGraphLens_subset_constraints hη b
    (smoothedLensSide d ρ hρ f hf) (smoothedSheetHeight d ρ f hf)
    (smoothedSheetHeight d ρ g hg) hp
  refine ⟨(p.fst,p.snd), ?_, rfl⟩
  exact ⟨(smoothedLensSide_nonpos_iff d ρ hρ f hf p.fst).mp hh.1, hh.2⟩

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
include hfg horder

/-- The compactness proof uses the original, explicitly parametrized K₀. -/
theorem isCompact_smoothedRoundedLens {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    IsCompact (smoothedRoundedLens d ρ hρ f g hf hg η b) := by
  have hK := (isCompact_thickenedSmoothedGraph hρ hb f g hf hg hfg horder).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.continuous
  apply hK.of_isClosed_subset
  · exact isClosed_le (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous
      continuous_const
  · exact smoothedRoundedLens_subset_thickened hρ hf hg hη b

/-- A uniform gradient lower bound on the actual constructed zero level. -/
theorem smoothedRoundedLensFunction_level_regular {η b : ℝ} (hη : 0 < η)
    (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b) :
    ∀ p, smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0 →
      (1/5:ℝ) ≤ ‖fderiv ℝ (smoothedRoundedLensFunction d ρ hρ f g hf hg η b) p‖ := by
  apply roundedGraphLensFunction_level_regular hη hb
    ((smoothedLensSide_contDiff d ρ hρ f hf).differentiable (by simp))
    ((smoothedSheetHeight_spec d hρ f hf).1.differentiable (by simp))
    ((smoothedSheetHeight_spec d hρ g hg).1.differentiable (by simp))
    (smoothedSheetHeight_le ρ hf hg hfg horder)
  · intro z hz _
    exact nearIdentityDiskDefiningFunction_derivative_bound_below _
      (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)) hηsmall hz
  · intro z
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=z) (smoothedSheetHeight_spec d hρ f hf).2.1
  · intro z
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=z) (smoothedSheetHeight_spec d hρ g hg).2.1

theorem isCompact_smoothedRoundedLens_level {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    IsCompact {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} := by
  apply (isCompact_smoothedRoundedLens hρ hf hg hfg horder hη hb).of_isClosed_subset
  · exact isClosed_eq (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous
      continuous_const
  · intro p hp
    exact hp.le

/-- The previously constructed equator is retained as the literal zero-level
subset, including every point of the original closed base sphere. -/
theorem smoothedEquator_subset_roundedLens_level {η b : ℝ} (hη : 0 < η) (hb : 2*η ≤ b) :
    smoothedEquator d ρ f g hf hg ⊆
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} := by
  rintro _ ⟨x, hx, rfl⟩
  let z := smoothedSheetBase d ρ f x
  have hz : smoothedLensSide d ρ hρ f hf z = 0 :=
    (smoothedLensSide_zero_iff d ρ hρ f hf z).mpr ⟨x, hx, rfl⟩
  have ht := roundedGraphLensFunction_midpoint_eq_zero hη hb
    (smoothedLensSide d ρ hρ f hf) (smoothedSheetHeight d ρ f hf)
    (smoothedSheetHeight d ρ g hg) hz (smoothedSheetHeight_le ρ hf hg hfg horder z)
  change roundedGraphLensFunction η b (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
    (WithLp.toLp 2 (z, smoothedEquatorHeight d ρ f g hf hg z)) = 0
  have hm : smoothedEquatorHeight d ρ f g hf hg z =
      (smoothedSheetHeight d ρ f hf z + smoothedSheetHeight d ρ g hg z)/2 := by
    simp only [smoothedEquatorHeight, smul_eq_mul]
    ring
  rw [hm]
  exact ht

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothedLensSide_nonpos_iff,
      ``ExtendibilityPaper.Geometry.smoothedLensSide_zero_iff,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensFunction_contDiff,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_subset_thickened,
      ``ExtendibilityPaper.Geometry.isCompact_smoothedRoundedLens,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensFunction_level_regular,
      ``ExtendibilityPaper.Geometry.isCompact_smoothedRoundedLens_level,
      ``ExtendibilityPaper.Geometry.smoothedEquator_subset_roundedLens_level] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
