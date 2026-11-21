import Mathlib
import ExtendibilityPaper.Degree.HomogeneousExtension
import ExtendibilityPaper.Degree.Integrality

/-!
# The degree of a self-map of the unit sphere

For a finite-dimensional real normed space `F` and `f : C(Sph F, Sph F)` we define
`sdegR f : ℝ := adeg μ g`, where `μ` is a fixed additive Haar measure and `g` is any smooth map with
`‖g x - homExt f x‖ ≤ ‖x‖ / 4 + 1 / 4` (a fixed choice), and `sdeg f : ℤ` is the integer with
`(sdeg f : ℝ) = sdegR f`.

Main results:

* `sdegR_eq_of_approx`, `sdeg_eq_adeg_of_approx`: any `C²` approximant with tolerance
  `ε ‖x‖ + ε`, `ε ≤ 1/4`, computes the degree;
* `sdeg_homotopy`: homotopic maps have equal degree;
* `sdeg_const`: constant maps have degree `0`;
* `sdeg_id`: the identity has degree `1`.
-/

open MeasureTheory Set Metric
open scoped ContDiff

namespace ExtendibilityPaper.Degree

set_option linter.unusedSectionVars false

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The fixed additive Haar measure used to define the sphere degree. -/
noncomputable abbrev sphMeasure (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : Measure F :=
  Measure.addHaar

private lemma cd2 {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ 2 g :=
  h.of_le (by exact ENat.LEInfty.out)

/-- A fixed smooth `1/4`-approximant of `homExt f`. -/
noncomputable def sphApprox (f : C(Sph F, Sph F)) : F → F :=
  haveI := FiniteDimensional.complete ℝ F
  Classical.choose (exists_contDiff_norm_sub_le (homExt f).continuous
    (ε := 1 / 4) (by norm_num))

lemma sphApprox_contDiff (f : C(Sph F, Sph F)) : ContDiff ℝ ∞ (sphApprox f) :=
  have := FiniteDimensional.complete ℝ F
  (Classical.choose_spec (exists_contDiff_norm_sub_le (homExt f).continuous
    (ε := 1 / 4) (by norm_num))).1

lemma sphApprox_close (f : C(Sph F, Sph F)) (x : F) :
    ‖sphApprox f x - homExt f x‖ ≤ (1 / 4) * ‖x‖ + 1 / 4 :=
  have := FiniteDimensional.complete ℝ F
  (Classical.choose_spec (exists_contDiff_norm_sub_le (homExt f).continuous
    (ε := 1 / 4) (by norm_num))).2 x

lemma coercive_of_approx_quarter (f : C(Sph F, Sph F)) {g : F → F} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ∀ x, ‖g x - homExt f x‖ ≤ ε * ‖x‖ + ε) : Coercive g := by
  refine ⟨3 / 4, by norm_num, 1 / 4, fun x => ?_⟩
  have := coercive_of_approx_homExt f h x
  have h0 := norm_nonneg x
  nlinarith

/-- The real-valued degree of a sphere map. -/
noncomputable def sdegR (f : C(Sph F, Sph F)) : ℝ := adeg (sphMeasure F) (sphApprox f)

/-- Any `C²` approximant with tolerance `ε ‖x‖ + ε`, `ε ≤ 1/4`, computes `sdegR`. -/
theorem sdegR_eq_of_approx (f : C(Sph F, Sph F)) {g : F → F} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hg : ContDiff ℝ 2 g) (h : ∀ x, ‖g x - homExt f x‖ ≤ ε * ‖x‖ + ε) :
    adeg (sphMeasure F) g = sdegR f := by
  have hco := coercive_of_approx_homExt f (sphApprox_close f)
  symm
  refine adeg_close (sphMeasure F) (cd2 (sphApprox_contDiff f)) hg (a := 3 / 4) (c := 1 / 4)
    (δ := 1 / 2) (c' := 1 / 2) (by norm_num) (fun x => ?_) (by norm_num) (fun x => ?_)
  · have := hco x; linarith
  · have h1 := sphApprox_close f x
    have h2 := h x
    have h3 : ‖sphApprox f x - g x‖ ≤ ‖sphApprox f x - homExt f x‖ + ‖g x - homExt f x‖ := by
      calc ‖sphApprox f x - g x‖ = ‖(sphApprox f x - homExt f x) - (g x - homExt f x)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h0 := norm_nonneg x
    nlinarith

lemma sdegR_mem_int (f : C(Sph F, Sph F)) : ∃ n : ℤ, sdegR f = n :=
  adeg_mem_int (sphMeasure F) (cd2 (sphApprox_contDiff f))
    (coercive_of_approx_quarter f le_rfl (sphApprox_close f))

/-- The integer degree of a self-map of the unit sphere. -/
noncomputable def sdeg (f : C(Sph F, Sph F)) : ℤ := Classical.choose (sdegR_mem_int f)

@[simp] lemma sdeg_cast (f : C(Sph F, Sph F)) : (sdeg f : ℝ) = sdegR f :=
  (Classical.choose_spec (sdegR_mem_int f)).symm

/-- **Packaging.**  Any `C²` approximant with tolerance `ε ‖x‖ + ε`, `ε ≤ 1/4`, of `homExt f`
computes the degree. -/
theorem sdeg_eq_adeg_of_approx (f : C(Sph F, Sph F)) {g : F → F} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hg : ContDiff ℝ 2 g) (h : ∀ x, ‖g x - homExt f x‖ ≤ ε * ‖x‖ + ε) :
    (sdeg f : ℝ) = adeg (sphMeasure F) g := by
  rw [sdeg_cast, sdegR_eq_of_approx f hε hg h]

/-- **Homotopy invariance** of the sphere degree. -/
theorem sdeg_homotopy {f g : C(Sph F, Sph F)} (hfg : f.Homotopic g) : sdeg f = sdeg g := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨H⟩ := hfg
  let K : ℝ × F → F := fun p => homExt (H.curry (Set.projIcc 0 1 zero_le_one p.1)) p.2
  have hp : Continuous (fun p : ℝ × F =>
      ((Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : unitInterval), p.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hK : Continuous K := (continuous_homExt_homotopy H).comp hp
  obtain ⟨K', hK'd, hK'⟩ := exists_contDiff_norm_sub_le_prod hK (ε := 1 / 8) (by norm_num)
  have hK2 : ContDiff ℝ 2 K' := cd2 hK'd
  have hcoer : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (7 / 8) * ‖x‖ - 1 / 8 ≤ ‖K' (t, x)‖ := by
    intro t _ x
    have h1 := hK' (t, x)
    have h2 : ‖K (t, x)‖ = ‖x‖ := norm_homExt _ _
    have h3 := norm_sub_norm_le (K (t, x)) (K' (t, x))
    rw [norm_sub_rev, h2] at h3
    simp only at h1
    linarith
  have key := adeg_homotopy (sphMeasure F) hK2 (a := 7 / 8) (c := 1 / 8) (by norm_num) hcoer
  have e0 : ∀ x, K (0, x) = homExt f x := fun x => by
    have : H.curry (Set.projIcc 0 1 zero_le_one 0) = f := by
      ext v; simp
    simp only [K, this]
  have e1 : ∀ x, K (1, x) = homExt g x := fun x => by
    have : H.curry (Set.projIcc 0 1 zero_le_one 1) = g := by
      ext v; simp
    simp only [K, this]
  have a0 := sdeg_eq_adeg_of_approx f (g := fun x => K' (0, x)) (ε := 1 / 8) (by norm_num)
    (hK2.comp (contDiff_const.prodMk contDiff_id)) (fun x => by
      have := hK' (0, x); rw [e0] at this; simp only at this; linarith)
  have a1 := sdeg_eq_adeg_of_approx g (g := fun x => K' (1, x)) (ε := 1 / 8) (by norm_num)
    (hK2.comp (contDiff_const.prodMk contDiff_id)) (fun x => by
      have := hK' (1, x); rw [e1] at this; simp only at this; linarith)
  exact_mod_cast a0.trans (key.trans a1.symm)

/-- Constant maps have degree zero. -/
theorem sdeg_const (v : Sph F) : sdeg (ContinuousMap.const (Sph F) v) = 0 := by
  set f : C(Sph F, Sph F) := ContinuousMap.const (Sph F) v
  have hco := coercive_of_approx_quarter f le_rfl (sphApprox_close f)
  have h0 : adeg (sphMeasure F) (sphApprox f) = 0 := by
    refine adeg_of_not_surjective (sphMeasure F) (cd2 (sphApprox_contDiff f)) hco
      ⟨-(v : F), ?_⟩
    rintro ⟨x, hx⟩
    have h1 := sphApprox_close f x
    rw [homExt_const, hx] at h1
    have e : -(v : F) - ‖x‖ • (v : F) = -(1 + ‖x‖) • (v : F) := by
      rw [neg_smul, add_smul, one_smul]; abel
    rw [e, norm_smul, v.2, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)] at h1
    have := norm_nonneg x
    linarith
  have : (sdeg f : ℝ) = 0 := by rw [sdeg_cast]; exact h0
  exact_mod_cast this

/-- The identity has degree one. -/
theorem sdeg_id : sdeg (ContinuousMap.id (Sph F)) = 1 := by
  have := sdeg_eq_adeg_of_approx (ContinuousMap.id (Sph F)) (g := id) (ε := 0) (by norm_num)
    contDiff_id (fun x => by simp [homExt_id])
  rw [adeg_id] at this
  exact_mod_cast this

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.sdegR_eq_of_approx,
      ``ExtendibilityPaper.Degree.sdeg_eq_adeg_of_approx,
      ``ExtendibilityPaper.Degree.sdeg_homotopy,
      ``ExtendibilityPaper.Degree.sdeg_const,
      ``ExtendibilityPaper.Degree.sdeg_id] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
