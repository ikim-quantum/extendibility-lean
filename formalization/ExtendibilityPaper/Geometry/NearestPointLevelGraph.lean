import ExtendibilityPaper.Geometry.NearestPointNormal
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Actual local C¹ graphs of positive distance levels

Squared distance is C¹ inside reach. In coordinates given by the actual
unit normal, its vertical derivative is multiplication by `2w` and its
horizontal derivative is zero. The C¹ implicit-function theorem therefore
constructs a local graph of the actual distance level, tangent to its
normal hyperplane. No manifold structure on the level is assumed.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- Every positive distance level below reach is an actual local C¹ graph
over its normal hyperplane. Its graph height and its derivative both vanish
at the base point. -/
theorem exists_local_C1_level_graph (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w) :
    ∃ ψ : normalHyperplane (levelNormal hS R w x) → ℝ,
      ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ HasFDerivAt (𝕜 := ℝ) ψ 0 0 ∧
      ∀ᶠ p in 𝓝 (0 : normalHyperplane (levelNormal hS R w x) × ℝ),
        infDist (x + (p.1 : E) + p.2 • levelNormal hS R w x) S = w ↔ ψ p.1 = p.2 := by
  let n := levelNormal hS R w x
  have hn : ‖n‖ = 1 := norm_levelNormal hS R hw hwR hx
  let V := normalHyperplane n
  let e : (V × ℝ) ≃L[ℝ] E := normalFrame n hn
  let F : V × ℝ → ℝ := fun p => infDist (x + e p) S ^ 2
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he, infDist_empty] at hx
      linarith
    · exact hne
  have hxR : x ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR)
  have hφ : ContDiffAt ℝ 1 (fun p : V × ℝ => x + e p) 0 :=
    contDiffAt_const.add e.contDiff.contDiffAt
  have hF : ContDiffAt ℝ 1 F 0 := by
    have hc := (contDiffOn_one_infDist_sq hS R hreach x hxR).contDiffAt
      (isOpen_thickening.mem_nhds hxR)
    have hc' : ContDiffAt ℝ 1 (fun z : E => infDist z S ^ 2) (x + e (0 : V × ℝ)) := by
      simpa only [map_zero, add_zero] using hc
    exact hc'.comp (0 : V × ℝ) hφ
  have hφd : HasFDerivAt (fun p : V × ℝ => x + e p) (e : (V × ℝ) →L[ℝ] E) 0 :=
    e.hasFDerivAt.const_add x
  have hdist : HasFDerivAt (fun p : V × ℝ => infDist (x + e p) S)
      (ContinuousLinearMap.snd ℝ V ℝ) 0 := by
    have hd := hasFDerivAt_infDist_levelNormal hS R hreach hw hwR hx
    have hd0 : HasFDerivAt (fun z : E => infDist z S)
        (innerSL ℝ n) (x + e (0 : V × ℝ)) := by
      simpa only [map_zero, add_zero] using hd
    have hd' := hd0.comp (0 : V × ℝ) hφd
    convert hd' using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro p
      change p.2 = inner ℝ n (e p)
      exact (inner_normalFrame n hn p).symm
  have hFd : HasFDerivAt F ((2 * w) • ContinuousLinearMap.snd ℝ V ℝ) 0 := by
    simpa only [F, map_zero, add_zero, hx, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, nsmul_eq_mul] using hdist.pow 2
  have hD : fderiv ℝ F 0 = (2 * w) • ContinuousLinearMap.snd ℝ V ℝ := hFd.fderiv
  have hinv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ V ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (2 * w)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hD, smul_smul]
      field_simp
    · ext
      simp [hD, smul_smul]
      field_simp
  have hhorizontal : fderiv ℝ F 0 ∘L ContinuousLinearMap.inl ℝ V ℝ = 0 := by
    ext v
    simp [hD]
  let ψ : V → ℝ := hF.implicitFunction (by norm_num) hinv
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · exact hF.implicitFunction_apply_self (by norm_num) hinv
  · exact hF.contDiffAt_implicitFunction (by norm_num) hinv
  · have hd := (hF.hasStrictFDerivAt_implicitFunction (by norm_num) hinv).hasFDerivAt
    simpa only [hhorizontal, ContinuousLinearMap.comp_zero, neg_zero, Prod.fst_zero] using hd
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv] with p hp
    have hsq : infDist (x + e p) S ^ 2 = w ^ 2 ↔ infDist (x + e p) S = w := by
      constructor
      · intro heq
        nlinarith [infDist_nonneg (x := x + e p) (s := S)]
      · intro heq
        rw [heq]
    have he : F 0 = w ^ 2 := by simp [F, hx]
    rw [he] at hp
    change infDist (x + e p) S ^ 2 = w ^ 2 ↔ ψ p.1 = p.2 at hp
    rw [hsq] at hp
    change infDist (x + ((p.1 : E) + p.2 • n)) S = w ↔ ψ p.1 = p.2 at hp
    simpa only [n, ← add_assoc] using hp

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.NearestPoint.exists_local_C1_level_graph do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in actual C1 distance-level graph"
