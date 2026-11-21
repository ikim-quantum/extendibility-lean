import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedRadial
import ExtendibilityPaper.Geometry.SmoothSelectedStarRoundification
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Small superlevels inside a radial collar are round disks

Pure analysis, no geometry. Let `g` be continuous, positive on the open ball of radius `R`
and zero on its boundary sphere. Suppose `g` is `C∞` on the open annulus `|‖v‖ - R| < η`
and strictly increasing inward along rays on `R - η ≤ ‖v‖ < R`, i.e. `Dg(v)·v < 0` there.
Then for every sufficiently small `ε > 0` the set

  `{v | ‖v‖ ≤ R ∧ ε ≤ g v}`

is roundifiable together with its open part `{v | ‖v‖ < R ∧ ε < g v}`: an ambient smooth
isotopy carries them onto a round closed ball and its open ball.

`g` need not be smooth away from the annulus. An explicit radial cutoff replaces it by a
constant deep inside the ball and removes it outside, without touching the level `g = ε`;
the resulting globally smooth function is radially transverse on its zero level in the
open ball, and the project's selected star-shaped roundification applies.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial cutoff: one on `R - η/2 ≤ ‖v‖ ≤ R`, zero for `‖v‖ ≤ R - 3η/4` and for
`R + η/2 ≤ ‖v‖`. -/
def annulusCutoff (R η : ℝ) (v : E) : ℝ :=
  Real.smoothTransition ((‖v‖^2 - (R - 3*η/4)^2) / ((R - η/2)^2 - (R - 3*η/4)^2)) *
    Real.smoothTransition (((R + η/2)^2 - ‖v‖^2) / ((R + η/2)^2 - R^2))

theorem contDiff_annulusCutoff (R η : ℝ) : ContDiff ℝ ∞ (annulusCutoff R η : E → ℝ) :=
  (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))

theorem annulusCutoff_nonneg (R η : ℝ) (v : E) : 0 ≤ annulusCutoff R η v :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem annulusCutoff_le_one (R η : ℝ) (v : E) : annulusCutoff R η v ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans (mul_one 1).le

theorem annulusCutoff_eq_one {R η : ℝ} (hη : 0 < η) (hηR : η < R) {v : E}
    (hlow : R - η/2 ≤ ‖v‖) (hup : ‖v‖ ≤ R) : annulusCutoff R η v = 1 := by
  have h1 : (R - η/2)^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (by linarith) hlow 2
  have h2 : ‖v‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg v) hup 2
  have hd1 : 0 < (R - η/2)^2 - (R - 3*η/4)^2 := by nlinarith
  have hd2 : 0 < (R + η/2)^2 - R^2 := by nlinarith
  unfold annulusCutoff
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd1).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd2).mpr (by linarith)), mul_one]

theorem annulusCutoff_eq_zero {R η : ℝ} (hη : 0 < η) (hηR : η < R) {v : E}
    (h : ‖v‖ ≤ R - 3*η/4 ∨ R + η/2 ≤ ‖v‖) : annulusCutoff R η v = 0 := by
  have hd1 : 0 < (R - η/2)^2 - (R - 3*η/4)^2 := by nlinarith
  have hd2 : 0 < (R + η/2)^2 - R^2 := by nlinarith
  unfold annulusCutoff
  rcases h with h | h
  · have h1 : ‖v‖^2 ≤ (R - 3*η/4)^2 := pow_le_pow_left₀ (norm_nonneg v) h 2
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le), zero_mul]
  · have h1 : (R + η/2)^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (by linarith) h 2
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le), mul_zero]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- **Small superlevels in a radial collar are roundifiable.** -/
theorem roundifiable_superlevel {g : E → ℝ} {R η : ℝ} (hη : 0 < η) (hηR : η < R)
    (hcont : Continuous g) (hpos : ∀ v, ‖v‖ < R → 0 < g v) (hzero : ∀ v, ‖v‖ = R → g v = 0)
    (hsmooth : ContDiffOn ℝ ∞ g {v | |‖v‖ - R| < η})
    (hrad : ∀ v, R - η ≤ ‖v‖ → ‖v‖ < R → fderiv ℝ g v v < 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      SmoothRoundIsotopy.Roundifiable {v : E | ‖v‖ ≤ R ∧ ε ≤ g v}
        {v : E | ‖v‖ < R ∧ ε < g v} 0 := by
  have hR : 0 < R := hη.trans hηR
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0:E) (R - η/2)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith)⟩ hcont.continuousOn
  have hm : 0 < g x₀ := hpos x₀ (by have := mem_closedBall_zero_iff.mp hx₀; linarith)
  have hmle : ∀ v, ‖v‖ ≤ R - η/2 → g x₀ ≤ g v := fun v hv =>
    hmin (mem_closedBall_zero_iff.mpr hv)
  refine ⟨g x₀, hm, fun ε hε hεm => ?_⟩
  set m := g x₀ with hmdef
  let χ : E → ℝ := annulusCutoff R η
  let gt : E → ℝ := fun v => χ v * g v + (1 - χ v) * m
  let f : E → ℝ := fun v => ε - gt v
  have hχ : ContDiff ℝ ∞ χ := contDiff_annulusCutoff R η
  have hprod : ContDiff ℝ ∞ (fun v => χ v * g v) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : |‖v‖ - R| < η
    · have hopen : IsOpen {v : E | |‖v‖ - R| < η} :=
        isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
      exact hχ.contDiffAt.mul (hsmooth.contDiffAt (hopen.mem_nhds hv))
    · have hopen : IsOpen {v : E | ‖v‖ < R - 3*η/4 ∨ R + η/2 < ‖v‖} :=
        (isOpen_lt continuous_norm continuous_const).union
          (isOpen_lt continuous_const continuous_norm)
      have hvmem : v ∈ {v : E | ‖v‖ < R - 3*η/4 ∨ R + η/2 < ‖v‖} := by
        rw [not_lt] at hv
        rcases le_abs'.mp hv with h | h
        · left; linarith
        · right; linarith
      have hev : (fun v => χ v * g v) =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
        filter_upwards [hopen.mem_nhds hvmem] with w hw
        change annulusCutoff R η w * g w = 0
        rw [annulusCutoff_eq_zero hη hηR (hw.imp le_of_lt le_of_lt), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub (hprod.add ((contDiff_const.sub hχ).mul contDiff_const))
  have hkey : ∀ v, ‖v‖ < R → (R - η/2 < ‖v‖ ∧ gt v = g v) ∨ (m ≤ gt v ∧ m ≤ g v) := by
    intro v hv
    by_cases h : ‖v‖ ≤ R - η/2
    · right
      have hg := hmle v h
      have h0 : 0 ≤ χ v := annulusCutoff_nonneg R η v
      refine ⟨?_, hg⟩
      change m ≤ χ v * g v + (1 - χ v) * m
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hg)]
    · left
      rw [not_le] at h
      refine ⟨h, ?_⟩
      change annulusCutoff R η v * g v + (1 - annulusCutoff R η v) * m = g v
      rw [annulusCutoff_eq_one hη hηR h.le hv.le]
      ring
  have hclosed : ball (0:E) R ∩ {x | f x ≤ 0} = {v | ‖v‖ ≤ R ∧ ε ≤ g v} := by
    ext v
    simp only [mem_inter_iff, mem_ball_zero_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hfv⟩
      have hfv' : ε ≤ gt v := by
        have : ε - gt v ≤ 0 := hfv
        linarith
      rcases hkey v hv with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨hv.le, h ▸ hfv'⟩
      · exact ⟨hv.le, by linarith⟩
    · rintro ⟨hv, hgv⟩
      have hlt : ‖v‖ < R := lt_of_le_of_ne hv (fun h => by rw [hzero v h] at hgv; linarith)
      refine ⟨hlt, ?_⟩
      change ε - gt v ≤ 0
      rcases hkey v hlt with ⟨_, h⟩ | ⟨h, _⟩
      · rw [h]; linarith
      · linarith
  have hopen : ball (0:E) R ∩ {x | f x < 0} = {v | ‖v‖ < R ∧ ε < g v} := by
    ext v
    simp only [mem_inter_iff, mem_ball_zero_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hfv⟩
      have hfv' : ε < gt v := by
        have : ε - gt v < 0 := hfv
        linarith
      rcases hkey v hv with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨hv, h ▸ hfv'⟩
      · exact ⟨hv, by linarith⟩
    · rintro ⟨hv, hgv⟩
      refine ⟨hv, ?_⟩
      change ε - gt v < 0
      rcases hkey v hv with ⟨_, h⟩ | ⟨h, _⟩
      · rw [h]; linarith
      · linarith
  have hK : IsCompact (ball (0:E) R ∩ {x | f x ≤ 0}) := by
    rw [hclosed]
    exact (isCompact_closedBall (0:E) R).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).and (isClosed_le continuous_const hcont))
      (fun v hv => mem_closedBall_zero_iff.mpr hv.1)
  have hzero' : f 0 < 0 := by
    change ε - gt 0 < 0
    rcases hkey 0 (by rw [norm_zero]; exact hR) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [norm_zero] at h; linarith
    · linarith
  have hrad' : ∀ x ∈ ball (0:E) R, f x = 0 → 0 < fderiv ℝ f x x := by
    intro v hv hfv
    have hv' := mem_ball_zero_iff.mp hv
    have hgt : gt v = ε := by
      have : ε - gt v = 0 := hfv
      linarith
    rcases hkey v hv' with ⟨hlow, _⟩ | ⟨h, _⟩
    · have hopenA : IsOpen {w : E | R - η/2 < ‖w‖ ∧ ‖w‖ < R} :=
        (isOpen_lt continuous_const continuous_norm).and
          (isOpen_lt continuous_norm continuous_const)
      have hev : f =ᶠ[𝓝 v] fun w => ε - g w := by
        filter_upwards [hopenA.mem_nhds ⟨hlow, hv'⟩] with w hw
        change ε - (annulusCutoff R η w * g w + (1 - annulusCutoff R η w) * m) = ε - g w
        rw [annulusCutoff_eq_one hη hηR hw.1.le hw.2.le]
        ring
      rw [hev.fderiv_eq, fderiv_const_sub]
      have := hrad v (by linarith) hv'
      rw [neg_apply]
      linarith
    · linarith
  have h := SmoothStarRadial.exists_selected_round_isotopy hf isOpen_ball hK (mem_ball_self hR)
    hzero' hrad'
  rw [hclosed, hopen] at h
  exact h

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed
