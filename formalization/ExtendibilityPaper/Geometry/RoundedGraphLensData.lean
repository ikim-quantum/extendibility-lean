import ExtendibilityPaper.Geometry.SmoothMaximum
import ExtendibilityPaper.Geometry.ThickenedGraphLensTopology
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # An explicit rounded graph-lens defining function

Two applications of the compact-kernel smooth maximum round the side/cap
corners. The literal sublevel is contained in the original graph lens, contains
its uniformly tightened constraints, and retains the whole midpoint equator
exactly. All sets use their stated closed boundary conventions.
-/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The side, lower cap and upper cap are the actual scalar constraints. -/
def roundedGraphLensFunction (η b : ℝ) (ψ lower upper : E → ℝ)
    (p : WithLp 2 (E × ℝ)) : ℝ :=
  smoothMaximum η (ψ p.fst)
    (smoothMaximum η (lower p.fst-b-p.snd) (p.snd-upper p.fst-b))

/-- The literal closed rounded sublevel. -/
def roundedGraphLens (η b : ℝ) (ψ lower upper : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | roundedGraphLensFunction η b ψ lower upper p ≤ 0}

theorem roundedGraphLensFunction_contDiff (η b : ℝ) {ψ lower upper : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper) :
    ContDiff ℝ ∞ (roundedGraphLensFunction η b ψ lower upper) := by
  have hfst : ContDiff ℝ ∞ (fun p : WithLp 2 (E × ℝ) => p.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  have hsnd : ContDiff ℝ ∞ (fun p : WithLp 2 (E × ℝ) => p.snd) :=
    contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  exact (smoothMaximum_contDiff η).comp ((hψ.comp hfst).prodMk
    ((smoothMaximum_contDiff η).comp
      ((((hl.comp hfst).sub contDiff_const).sub hsnd).prodMk
        ((hsnd.sub (hu.comp hfst)).sub contDiff_const))))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem roundedGraphLensFunction_constraints {η : ℝ} (hη : 0 < η) (b : ℝ)
    (ψ lower upper : E → ℝ) (p : WithLp 2 (E × ℝ)) :
    ψ p.fst ≤ roundedGraphLensFunction η b ψ lower upper p ∧
      lower p.fst-b-p.snd ≤ roundedGraphLensFunction η b ψ lower upper p ∧
      p.snd-upper p.fst-b ≤ roundedGraphLensFunction η b ψ lower upper p := by
  have ho := max_le_smoothMaximum hη (ψ p.fst)
    (smoothMaximum η (lower p.fst-b-p.snd) (p.snd-upper p.fst-b))
  have hi := max_le_smoothMaximum hη (lower p.fst-b-p.snd) (p.snd-upper p.fst-b)
  exact ⟨(le_max_left _ _).trans ho,
    (le_max_left _ _).trans (hi.trans ((le_max_right _ _).trans ho)),
    (le_max_right _ _).trans (hi.trans ((le_max_right _ _).trans ho))⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Both stages together move the maximum of the constraints by at most η. -/
theorem roundedGraphLensFunction_le_max_add {η : ℝ} (hη : 0 < η) (b : ℝ)
    (ψ lower upper : E → ℝ) (p : WithLp 2 (E × ℝ)) :
    roundedGraphLensFunction η b ψ lower upper p ≤
      max (ψ p.fst) (max (lower p.fst-b-p.snd) (p.snd-upper p.fst-b)) + η := by
  let s := ψ p.fst
  let l := lower p.fst-b-p.snd
  let u := p.snd-upper p.fst-b
  have hi := smoothMaximum_le_max_add hη l u
  have ho := smoothMaximum_le_max_add hη s (smoothMaximum η l u)
  have hsl : s ≤ max s (max l u) + η/2 := by
    linarith [le_max_left s (max l u)]
  have hsu : smoothMaximum η l u ≤ max s (max l u) + η/2 :=
    hi.trans (by linarith [le_max_right s (max l u)])
  have hmax := max_le hsl hsu
  change smoothMaximum η s (smoothMaximum η l u) ≤ _
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem roundedGraphLens_subset_constraints {η : ℝ} (hη : 0 < η) (b : ℝ)
    (ψ lower upper : E → ℝ) :
    roundedGraphLens η b ψ lower upper ⊆
      {p | ψ p.fst ≤ 0 ∧ lower p.fst-b ≤ p.snd ∧ p.snd ≤ upper p.fst+b} := by
  intro p hp
  have h := roundedGraphLensFunction_constraints hη b ψ lower upper p
  change roundedGraphLensFunction η b ψ lower upper p ≤ 0 at hp
  exact ⟨h.1.trans hp, by linarith [h.2.1], by linarith [h.2.2]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem tightened_constraints_subset_roundedGraphLens {η : ℝ} (hη : 0 < η) (b : ℝ)
    (ψ lower upper : E → ℝ) :
    {p : WithLp 2 (E × ℝ) | ψ p.fst ≤ -η ∧
      lower p.fst-b+η ≤ p.snd ∧ p.snd ≤ upper p.fst+b-η} ⊆
        roundedGraphLens η b ψ lower upper := by
  rintro p ⟨hs, hl, hu⟩
  have hh := roundedGraphLensFunction_le_max_add hη b ψ lower upper p
  have hm : max (ψ p.fst) (max (lower p.fst-b-p.snd) (p.snd-upper p.fst-b)) ≤ -η :=
    max_le hs (max_le (by linarith) (by linarith))
  change roundedGraphLensFunction η b ψ lower upper p ≤ 0
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The midpoint equator is left EXACTLY on the zero level. -/
theorem roundedGraphLensFunction_midpoint_eq_zero {η b : ℝ} (hη : 0 < η)
    (hb : 2*η ≤ b) (ψ lower upper : E → ℝ) {z : E}
    (hψ : ψ z = 0) (horder : lower z ≤ upper z) :
    roundedGraphLensFunction η b ψ lower upper
      (WithLp.toLp 2 (z, (lower z+upper z)/2)) = 0 := by
  let l := lower z-b-(lower z+upper z)/2
  let u := (lower z+upper z)/2-upper z-b
  have hl : l ≤ -b := by dsimp [l]; linarith
  have hu : u ≤ -b := by dsimp [u]; linarith
  have hinner : smoothMaximum η l u ≤ -b+η/2 :=
    (smoothMaximum_le_max_add hη l u).trans (by linarith [max_le hl hu])
  change smoothMaximum η (ψ z) (smoothMaximum η l u) = 0
  rw [hψ]
  exact smoothMaximum_eq_left hη (by linarith)

theorem isClosed_roundedGraphLens (η b : ℝ) {ψ lower upper : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper) :
    IsClosed (roundedGraphLens η b ψ lower upper) :=
  isClosed_le (roundedGraphLensFunction_contDiff η b hψ hl hu).continuous continuous_const

/-- Compactness follows from containment in the actual compact lens. -/
theorem isCompact_roundedGraphLens {η : ℝ} (hη : 0 < η) (b : ℝ)
    {ψ lower upper : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (hK : IsCompact {p : WithLp 2 (E × ℝ) |
      ψ p.fst ≤ 0 ∧ lower p.fst-b ≤ p.snd ∧ p.snd ≤ upper p.fst+b}) :
    IsCompact (roundedGraphLens η b ψ lower upper) :=
  hK.of_isClosed_subset (isClosed_roundedGraphLens η b hψ hl hu)
    (roundedGraphLens_subset_constraints hη b ψ lower upper)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_contDiff,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_constraints,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_le_max_add,
      ``ExtendibilityPaper.Geometry.roundedGraphLens_subset_constraints,
      ``ExtendibilityPaper.Geometry.tightened_constraints_subset_roundedGraphLens,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_midpoint_eq_zero,
      ``ExtendibilityPaper.Geometry.isCompact_roundedGraphLens] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
