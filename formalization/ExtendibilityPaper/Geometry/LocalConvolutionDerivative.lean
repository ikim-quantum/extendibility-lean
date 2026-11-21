import ExtendibilityPaper.Geometry.NormalizedConvolutionLipschitz
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Local differentiation of convolution on the translated kernel support

The input need only be C¹ on an open neighborhood of the translated compact
kernel support. A smooth cutoff constructs a compactly supported C¹ function
agreeing with the input on a neighborhood of that support. Both convolution
and its derivative therefore agree locally with the compactly supported case.
No global smoothness, continuity, or compact support of the input is assumed.
-/

noncomputable section
open Set Metric Filter MeasureTheory ContinuousLinearMap Topology
open scoped Convolution ContDiff

namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual compactly supported C¹ localization, agreeing with the input
on an open neighborhood of the prescribed compact set. -/
theorem exists_compact_c1_localization {K U : Set E} {f : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ EqOn g f V := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, _hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞))
      (isOpen_thickening (δ := δ) (E := K))
      (isClosed_cthickening (δ := δ / 2) (E := K))
      (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hχtsupp : tsupport χ = cthickening δ K := by
    rw [tsupport, hχsupp, closure_thickening hδ]
  have hχcompact : HasCompactSupport χ := by
    rw [HasCompactSupport, hχtsupp]
    exact hK.cthickening
  let g : E → F := fun z => χ z • f z
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · apply hχ.contDiffAt.smul
      apply hf.contDiffAt
      exact hU.mem_nhds (hδU (hχtsupp ▸ hz))
    · have heq : g =ᶠ[𝓝 z] (fun _ => (0 : F)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
        simp only [g, image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨g, hχcompact.smul_right, hg, thickening (δ / 2) K,
    isOpen_thickening, self_subset_thickening (half_pos hδ) K, ?_⟩
  intro z hz
  dsimp [g]
  rw [(hχone z).mp (thickening_subset_cthickening (δ / 2) K hz), one_smul]

section Convolution

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [SFinite μ] [Measure.IsAddLeftInvariant μ]

/-- Differentiate the input factor using only C¹ regularity near the
translated compact kernel support. The input can be arbitrary elsewhere. -/
theorem hasFDerivAt_convolution_right_of_contDiffOn
    (L : A →L[ℝ] F →L[ℝ] B) {φ : E → A} {f : E → F} {U : Set E} {x : E}
    (hφ : HasCompactSupport φ) (hφi : LocallyIntegrable φ μ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hx : ∀ t ∈ tsupport φ, x - t ∈ U) :
    HasFDerivAt (φ ⋆[L, μ] f) ((φ ⋆[L.precompR E, μ] fderiv ℝ f) x) x := by
  let K : Set E := (fun t => x - t) '' tsupport φ
  have hK : IsCompact K := hφ.isCompact.image (continuous_const.sub continuous_id)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hx t ht
  obtain ⟨g, hgc, hgd, V, hVo, hKV, hgf⟩ :=
    exists_compact_c1_localization hK hU hKU hf
  obtain ⟨ε, hε, hεV⟩ := hK.exists_thickening_subset_open hVo hKV
  have htranslate {z t : E} (hz : z ∈ ball x ε) (ht : t ∈ tsupport φ) : z - t ∈ V := by
    apply hεV
    apply mem_thickening_iff.mpr
    refine ⟨x - t, ⟨t, ht, rfl⟩, ?_⟩
    simpa only [dist_sub_right] using (mem_ball.mp hz)
  have hconv : (φ ⋆[L, μ] g) =ᶠ[𝓝 x] (φ ⋆[L, μ] f) := by
    filter_upwards [ball_mem_nhds x hε] with z hz
    simp only [convolution_def]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ tsupport φ
    · rw [hgf (htranslate hz ht)]
    · simp only [image_eq_zero_of_notMem_tsupport ht, map_zero, zero_apply]
  have hDf (y : E) (hy : y ∈ V) : fderiv ℝ g y = fderiv ℝ f y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact hgf hz
  have hDconv : (φ ⋆[L.precompR E, μ] fderiv ℝ g) x =
      (φ ⋆[L.precompR E, μ] fderiv ℝ f) x := by
    simp only [convolution_def]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ tsupport φ
    · rw [hDf (x - t) (hKV ⟨t, ht, rfl⟩)]
    · simp only [image_eq_zero_of_notMem_tsupport ht, map_zero, zero_apply]
  have hD := hgc.hasFDerivAt_convolution_right L hφi hgd x
  rw [hDconv] at hD
  exact hD.congr_of_eventuallyEq hconv.symm

/-- The corresponding equality for the actual total Fréchet derivative. -/
theorem fderiv_convolution_right_of_contDiffOn
    (L : A →L[ℝ] F →L[ℝ] B) {φ : E → A} {f : E → F} {U : Set E} {x : E}
    (hφ : HasCompactSupport φ) (hφi : LocallyIntegrable φ μ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hx : ∀ t ∈ tsupport φ, x - t ∈ U) :
    fderiv ℝ (φ ⋆[L, μ] f) x = (φ ⋆[L.precompR E, μ] fderiv ℝ f) x :=
  (hasFDerivAt_convolution_right_of_contDiffOn L hφ hφi hU hf hx).fderiv

end Convolution

section Normalized

variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The normalized bump convolution differentiates the original input on
any open C¹ region containing the translated closed kernel ball. -/
theorem hasFDerivAt_normalizedConvolution_of_contDiffOn
    (φ : ContDiffBump (0 : E)) {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hx : ∀ t ∈ closedBall (0 : E) φ.rOut, x - t ∈ U) :
    HasFDerivAt (normalizedConvolution φ f)
      (normalizedConvolution φ (fderiv ℝ f) x) x := by
  have hD := hasFDerivAt_convolution_right_of_contDiffOn
    (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    (φ.hasCompactSupport_normed (μ := volume))
    (φ.integrable_normed (μ := volume)).locallyIntegrable hU hf
    (by simpa only [φ.tsupport_normed_eq] using hx)
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
    ext a D
    rfl
  simpa only [hL, normalizedConvolution] using hD

/-- Exact equality of the actual derivative and normalized convolution of
the input's actual derivative; no chosen smooth extension occurs here. -/
theorem fderiv_normalizedConvolution_of_contDiffOn
    (φ : ContDiffBump (0 : E)) {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hx : ∀ t ∈ closedBall (0 : E) φ.rOut, x - t ∈ U) :
    fderiv ℝ (normalizedConvolution φ f) x = normalizedConvolution φ (fderiv ℝ f) x :=
  (hasFDerivAt_normalizedConvolution_of_contDiffOn φ hU hf hx).fderiv

end Normalized

open Lean Elab Command in
run_cmd do
  for decl in #[``exists_compact_c1_localization,
      ``hasFDerivAt_convolution_right_of_contDiffOn,
      ``fderiv_convolution_right_of_contDiffOn,
      ``hasFDerivAt_normalizedConvolution_of_contDiffOn,
      ``fderiv_normalizedConvolution_of_contDiffOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
