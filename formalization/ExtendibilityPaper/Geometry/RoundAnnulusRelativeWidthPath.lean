import ExtendibilityPaper.Geometry.RoundAnnulusRelativeReference
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Connected.PathConnected

/-! # Actual relative tame paths between concentric annulus widths

The native sphere-times-interval source is retained. Smooth interpolation of
its physical radial map gives a genuine tame parameter family at scale R.
The fixed-boundary lifting theorem retains these parameters exactly, so the
relative path has the literal radial immersion at every time. The reference
is the original terminal reference with its full closed outer collar.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.RoundAnnulus
open TameParameterSpace TameRelative

/-- Smooth interpolation from terminal thickness 2R to the supplied width. -/
def interpolatedWidth (R w u : ℝ) : ℝ :=
  (1-Real.smoothTransition u)*(2*R)+Real.smoothTransition u*w

@[simp] theorem interpolatedWidth_zero (R w : ℝ) : interpolatedWidth R w 0=2*R := by
  simp [interpolatedWidth,Real.smoothTransition.zero_of_nonpos le_rfl]

@[simp] theorem interpolatedWidth_one (R w : ℝ) : interpolatedWidth R w 1=w := by
  simp [interpolatedWidth,Real.smoothTransition.one_of_one_le le_rfl]

theorem interpolatedWidth_bounds {R w : ℝ} (hw : 2*R≤w) (u : ℝ) :
    2*R≤ interpolatedWidth R w u ∧ interpolatedWidth R w u≤w := by
  have hs := Real.smoothTransition.nonneg u
  have ht := Real.smoothTransition.le_one u
  unfold interpolatedWidth
  constructor <;> nlinarith

theorem contDiff_interpolatedWidth (R w : ℝ) : ContDiff ℝ ∞ (interpolatedWidth R w) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

variable (d : ℕ) [NeZero d]

/-- Actual joint smoothness of the radial immersion under any smooth width
variation, in the native half-space source atlas. -/
theorem contMDiff_physicalMap_width_family (center : Ambient d) (L : ℝ)
    (v : ℝ→ℝ) (hv : ContDiff ℝ ∞ v) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : ℝ×Source d => physicalMap d center L (v p.1) p.2) := by
  have ht₀ : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun p : Source d => p.2.val) := contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hn₀ : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p : Source d => (p.1 : Ambient d)) :=
    (RoundBall.contMDiff_boundary_coe d).comp contMDiff_fst
  have ht := ht₀.comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (Source d))
  have hn := hn₀.comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (Source d))
  exact contMDiff_const.add ((contMDiff_const.sub
    ((hv.contMDiff.comp contMDiff_fst).mul (ht.comp contMDiff_snd))).smul
      (hn.comp contMDiff_snd))

variable (center : Ambient d) (L R w : ℝ)
variable (hR : 0<R) (hw : 2*R≤w) (hinner : R≤L-w)

/-- Every actual intermediate annulus has the same genuine tame radius R. -/
def widthPoint (u : ℝ) : Point (boundary d) R :=
  point d center L (interpolatedWidth R w u) R
    (by have := (interpolatedWidth_bounds hw u).1; linarith)
    (by have := (interpolatedWidth_bounds hw u).2; linarith)
    hR
    (by have := (interpolatedWidth_bounds hw u).1; linarith)
    (by have := (interpolatedWidth_bounds hw u).2; linarith)

@[simp] theorem widthPoint_map (u : ℝ) (x : Source d) :
    (widthPoint d center L R w hR hw hinner u).f.map x =
      physicalMap d center L (interpolatedWidth R w u) x := rfl

theorem continuous_widthPoint : Continuous (widthPoint d center L R w hR hw hinner) :=
  Point.continuous_of_jointly_smooth_immersion _
    (contMDiff_physicalMap_width_family d center L (interpolatedWidth R w)
      (contDiff_interpolatedWidth R w))

variable (hL : 4*R≤L)

@[simp] theorem widthPoint_zero :
    widthPoint d center L R w hR hw hinner 0 =
      (terminalReference d center L R hR hL).base := by
  apply Point.eq_of_immersion_eq
  simp only [widthPoint,point,interpolatedWidth_zero,terminalReference,terminalPoint]

/-- The lift keeps the original radial immersion exactly; no change of
source coordinates is introduced by fixed-boundary coverage. -/
theorem exists_relative_width_family :
    ∃ q : ℝ → Region (terminalReference d center L R hR hL), Continuous q ∧
      q 0=Region.basePoint (terminalReference d center L R hR hL) ∧
      ∀ u, (q u).val=widthPoint d center L R w hR hw hinner u := by
  obtain ⟨q,hq,heq⟩ := (terminalReference d center L R hR hL).covers_fixed_boundary_family
    (widthPoint d center L R w hR hw hinner)
    (continuous_widthPoint d center L R w hR hw hinner) 0
    (widthPoint_zero d center L R w hR hw hinner hL) (by
      intro u n hn
      obtain ⟨x,rfl⟩ := hn
      change physicalMap d center L (interpolatedWidth R w u) (outerInclusion d x) =
        physicalMap d center L (2*R) (outerInclusion d x)
      simp only [physicalMap_outer])
  refine ⟨q,hq,?_,heq⟩
  apply Subtype.ext
  exact (heq 0).trans (widthPoint_zero d center L R w hR hw hinner hL)

include hw hinner in
/-- An actual path from terminal thickness 2R to the given wide shell, in
one fixed relative reference. Reversing it expands the concentric hole to
the terminal annulus. Its full time-dependent physical formula is literal. -/
theorem exists_relative_width_path :
    ∃ q : Region (terminalReference d center L R hR hL),
      (∀ x, q.val.f.map x=physicalMap d center L w x) ∧
      ∃ γ : Path (Region.basePoint (terminalReference d center L R hR hL)) q,
        ∀ (u : unitInterval) (x : Source d),
          (γ u).val.f.map x=physicalMap d center L (interpolatedWidth R w u.val) x := by
  obtain ⟨q,hq,hzero,heq⟩ := exists_relative_width_family d center L R w hR hw hinner hL
  let γ : Path (Region.basePoint (terminalReference d center L R hR hL)) (q 1) :=
    { toFun := fun u => q u.val
      continuous_toFun := hq.comp continuous_subtype_val
      source' := hzero
      target' := rfl }
  refine ⟨q 1,?_,γ,?_⟩
  · intro x
    rw [heq,widthPoint_map,interpolatedWidth_one]
  · intro u x
    change (q u.val).val.f.map x=_
    rw [heq,widthPoint_map]

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.interpolatedWidth_bounds,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contDiff_interpolatedWidth,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contMDiff_physicalMap_width_family,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint_map,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.continuous_widthPoint,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint_zero,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_relative_width_family,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_relative_width_path] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
