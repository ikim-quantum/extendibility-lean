import Mathlib
import ExtendibilityPaper.Degree.AnalyticSetup

/-!
# The count formula for the analytic degree

For a `C¹` coercive map `g : F → F` of a finite-dimensional real normed space and a regular value
`y` of `g` (i.e. `det Dg x ≠ 0` whenever `g x = y`) we prove:

* `finite_preimage_regular`: the fibre `g ⁻¹' {y}` is finite (compact by coercivity, discrete by
  the inverse function theorem);
* `Phi_bump_eq_sum_sign`: for all sufficiently small `ρ`,
  `Φ(g, bump_{y,ρ}) = ∑_{x ∈ g⁻¹ y} sign (det Dg x)`;
* `Phi_bump_eq_zero_of_not_mem_range`: the empty case, `y ∉ range g`.

The proof of the count formula decomposes the integral over disjoint neighbourhoods on which `g`
is a diffeomorphism onto an open set containing `y` and applies the change of variables formula.
-/

open MeasureTheory Set Metric Filter Topology

namespace ExtendibilityPaper.Degree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The Jacobian determinant of `g` at `z`. -/
noncomputable abbrev detD (g : F → F) (z : F) : ℝ := LinearMap.det (fderiv ℝ g z : F →ₗ[ℝ] F)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_detD {g : F → F} (hg : ContDiff ℝ 1 g) : Continuous (detD g) :=
  ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv one_ne_zero)

omit [MeasurableSpace F] [BorelSpace F] in
/-- Local chart around a point with nonvanishing Jacobian: inside any neighbourhood `V` there is an
open `U ∋ x` on which `g` is injective, with open image, and with constant sign of the Jacobian. -/
lemma exists_local_chart {g : F → F} (hg : ContDiff ℝ 1 g) {x : F} (hx : detD g x ≠ 0)
    {V : Set F} (hV : V ∈ 𝓝 x) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ InjOn g U ∧ IsOpen (g '' U) ∧
      ∀ z ∈ U, SignType.sign (detD g z) = SignType.sign (detD g x) := by
  have hd : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt one_ne_zero
  let e : F ≃L[ℝ] F :=
    (LinearMap.equivOfDetNeZero (fderiv ℝ g x : F →ₗ[ℝ] F) hx).toContinuousLinearEquiv
  have he : (e : F →L[ℝ] F) = fderiv ℝ g x := by ext v; rfl
  have hd' : HasStrictFDerivAt g (e : F →L[ℝ] F) x := he ▸ hd
  let φ := hd'.toOpenPartialHomeomorph g
  have hφx : x ∈ φ.source := hd'.mem_toOpenPartialHomeomorph_source
  have hφc : (φ : F → F) = g := hd'.toOpenPartialHomeomorph_coe
  obtain ⟨S, hSo, hxS, hS⟩ : ∃ S : Set F, IsOpen S ∧ x ∈ S ∧
      ∀ z ∈ S, SignType.sign (detD g z) = SignType.sign (detD g x) := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨{z | detD g z < 0}, isOpen_lt (continuous_detD hg) continuous_const, h,
        fun z hz => by rw [sign_neg hz, sign_neg h]⟩
    · exact ⟨{z | 0 < detD g z}, isOpen_lt continuous_const (continuous_detD hg), h,
        fun z hz => by rw [sign_pos hz, sign_pos h]⟩
  have hUo : IsOpen (φ.source ∩ interior V ∩ S) :=
    (φ.open_source.inter isOpen_interior).inter hSo
  have hsub : φ.source ∩ interior V ∩ S ⊆ φ.source := fun z hz => hz.1.1
  refine ⟨φ.source ∩ interior V ∩ S, hUo, ⟨⟨hφx, mem_interior_iff_mem_nhds.2 hV⟩, hxS⟩,
    fun z hz => interior_subset hz.1.2, ?_, ?_, fun z hz => hS z hz.2⟩
  · rw [← hφc]; exact φ.injOn.mono hsub
  · rw [← hφc]; exact φ.isOpen_image_of_subset_source hUo hsub

/-- **Finiteness of regular fibres.** -/
theorem finite_preimage_regular {g : F → F} {y : F} (hg1 : ContDiff ℝ 1 g) (hg : Coercive g)
    (hy : ∀ x, g x = y → detD g x ≠ 0) : (g ⁻¹' {y}).Finite := by
  have hK : IsCompact (g ⁻¹' {y}) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_singleton.preimage hg1.continuous)
      (hg.isBounded_preimage Bornology.isBounded_singleton)
  have hdisc : IsDiscrete (g ⁻¹' {y}) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro a ha
    obtain ⟨U, hUo, haU, -, hinj, -, -⟩ :=
      exists_local_chart hg1 (hy a ha) (Filter.univ_mem : (univ : Set F) ∈ 𝓝 a)
    refine ⟨U, hUo, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hzU, hz⟩
      have : g z = g a := by
        have h2 : g a = y := ha
        rw [hz, h2]
      exact hinj hzU haU this
    · rintro rfl; exact ⟨haU, ha⟩
  exact hK.finite hdisc

/-- The contribution of one chart: if `g` is injective on an open set `U` with constant Jacobian
sign `s`, and `ball y ρ ⊆ g '' U`, then `∫_U bump(g z) det Dg z = s`. -/
lemma setIntegral_piece (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F} (hg1 : ContDiff ℝ 1 g)
    {U : Set F} (hU : IsOpen U) (hinj : InjOn g U) {s : SignType}
    (hsign : ∀ z ∈ U, SignType.sign (detD g z) = s) (y : F) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball y ρ ⊆ g '' U) :
    ∫ z in U, bump μ y ρ (g z) * detD g z ∂μ = (s : ℝ) := by
  have h1 : ∫ z in U, bump μ y ρ (g z) * detD g z ∂μ =
      ∫ z in U, (s : ℝ) * (|(fderiv ℝ g z).det| • bump μ y ρ (g z)) ∂μ := by
    refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
    have := sign_mul_abs (detD g z)
    rw [hsign z hz] at this
    simp only [smul_eq_mul]
    change bump μ y ρ (g z) * detD g z = (s : ℝ) * (|detD g z| * bump μ y ρ (g z))
    rw [← mul_assoc, this]; ring
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet
    (f' := fderiv ℝ g)
    (fun z _ => (hg1.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hinj
    (bump μ y ρ)
  have h3 : ∫ w in g '' U, bump μ y ρ w ∂μ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_bump μ y hρ]
    intro w hw
    by_contra hne
    exact hw (hball (support_bump_subset μ y hρ hne))
  rw [h1, integral_const_mul, ← h2, h3, mul_one]

/-- **Count formula.**  For a `C¹` coercive map and a regular value `y`, the integral of the
normalised bump of small radius against `det Dg ∘ g` equals the signed count of the fibre. -/
theorem Phi_bump_eq_sum_sign (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F} {y : F}
    (hg1 : ContDiff ℝ 1 g) (hg : Coercive g) (hy : ∀ x, g x = y → detD g x ≠ 0) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      Phi μ g (bump μ y ρ) =
        ∑ x ∈ (finite_preimage_regular hg1 hg hy).toFinset,
          ((SignType.sign (detD g x) : SignType) : ℝ) := by
  classical
  have hKfin := finite_preimage_regular hg1 hg hy
  obtain ⟨W, hW, hWd⟩ := hKfin.t2_separation
  have hex : ∀ x ∈ g ⁻¹' {y}, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ U ⊆ W x ∧ InjOn g U ∧
      IsOpen (g '' U) ∧ ∀ z ∈ U, SignType.sign (detD g z) = SignType.sign (detD g x) :=
    fun x hx => exists_local_chart hg1 (hy x hx) ((hW x).2.mem_nhds (hW x).1)
  choose! U hU using hex
  set Ω : Set F := ⋃ x ∈ g ⁻¹' {y}, U x with hΩ
  have hΩo : IsOpen Ω := isOpen_biUnion fun x hx => (hU x hx).1
  -- compact set away from Ω
  have hT : IsCompact (g ⁻¹' closedBall y 1) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage hg1.continuous)
      (hg.isBounded_preimage Metric.isBounded_closedBall)
  have hC : IsCompact (g ⁻¹' closedBall y 1 \ Ω) := hT.diff hΩo
  obtain ⟨a, ha, hamin⟩ := hC.exists_forall_le' (f := fun z => dist (g z) y) (a := 0)
    ((hg1.continuous.dist continuous_const).continuousOn) (fun z hz => by
      rw [dist_pos]
      intro hgz
      exact hz.2 (mem_biUnion (show z ∈ g ⁻¹' {y} from hgz) (hU z hgz).2.1))
  have hGo : IsOpen (⋂ x ∈ g ⁻¹' {y}, g '' U x) :=
    hKfin.isOpen_biInter fun x hx => (hU x hx).2.2.2.2.1
  have hyG : y ∈ ⋂ x ∈ g ⁻¹' {y}, g '' U x := by
    simp only [mem_iInter]
    intro x hx
    exact ⟨x, (hU x hx).2.1, hx⟩
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hGo y hyG
  refine ⟨min (min a ε) 1, by positivity, fun ρ hρ hρ0 => ?_⟩
  have hρa : ρ < a := lt_of_lt_of_le hρ0 ((min_le_left _ _).trans (min_le_left _ _))
  have hρε : ρ < ε := lt_of_lt_of_le hρ0 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρ0 (min_le_right _ _)
  have hin : ∀ z, g z ∈ ball y ρ → z ∈ Ω := by
    intro z hz
    by_contra hzΩ
    have hzT : z ∈ g ⁻¹' closedBall y 1 := by
      simp only [mem_preimage, mem_closedBall]
      have : dist (g z) y < ρ := hz
      linarith
    have := hamin z ⟨hzT, hzΩ⟩
    have h2 : dist (g z) y < ρ := hz
    linarith
  have hball : ∀ x ∈ g ⁻¹' {y}, ball y ρ ⊆ g '' U x := by
    intro x hx w hw
    have : w ∈ ⋂ x ∈ g ⁻¹' {y}, g '' U x :=
      hεG (ball_subset_ball hρε.le hw)
    simp only [mem_iInter] at this
    exact this x hx
  have hint := integrable_integrand μ hg1 hg
    ((contDiff_bump μ y hρ).continuous) (hasCompactSupport_bump μ y hρ)
  have hΩeq : Ω = ⋃ x ∈ hKfin.toFinset, U x := by
    ext z; simp [hΩ]
  unfold Phi
  have h0 : ∫ z in Ω, bump μ y ρ (g z) * LinearMap.det (fderiv ℝ g z : F →ₗ[ℝ] F) ∂μ =
      ∫ z, bump μ y ρ (g z) * LinearMap.det (fderiv ℝ g z : F →ₗ[ℝ] F) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have : bump μ y ρ (g z) = 0 := by
      by_contra hne
      exact hz (hin z (support_bump_subset μ y hρ hne))
    simp [this]
  rw [← h0, hΩeq]
  have hdisj : (↑hKfin.toFinset : Set F).Pairwise (Function.onFun Disjoint U) := by
    intro a ha b hb hab
    have ha' : a ∈ g ⁻¹' {y} := by simpa using ha
    have hb' : b ∈ g ⁻¹' {y} := by simpa using hb
    exact (hWd ha' hb' hab).mono (hU a ha').2.2.1 (hU b hb').2.2.1
  rw [integral_biUnion_finset _ (fun x hx => (hU x (by simpa using hx)).1.measurableSet) hdisj
    (fun x hx => hint.integrableOn)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ∈ g ⁻¹' {y} := by simpa using hx
  obtain ⟨h1, -, -, h4, -, h6⟩ := hU x hx'
  exact setIntegral_piece μ hg1 h1 h4 h6 y hρ (hball x hx')

/-- **Empty fibre.**  If `y ∉ range g`, then `Φ(g, bump_{y,ρ}) = 0` for small `ρ`. -/
theorem Phi_bump_eq_zero_of_not_mem_range (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}
    {y : F} (hg1 : ContDiff ℝ 1 g) (hg : Coercive g) (hy : y ∉ range g) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → Phi μ g (bump μ y ρ) = 0 := by
  have hreg : ∀ x, g x = y → detD g x ≠ 0 := fun x hx => absurd ⟨x, hx⟩ hy
  obtain ⟨ρ₀, hρ₀, h⟩ := Phi_bump_eq_sum_sign μ hg1 hg hreg
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' => ?_⟩
  rw [h ρ hρ hρ']
  have : (finite_preimage_regular hg1 hg hreg).toFinset = ∅ := by
    ext x
    simp only [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.notMem_empty,
      iff_false]
    exact fun hx => hy ⟨x, hx⟩
  rw [this, Finset.sum_empty]

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.exists_local_chart,
      ``ExtendibilityPaper.Degree.finite_preimage_regular,
      ``ExtendibilityPaper.Degree.setIntegral_piece,
      ``ExtendibilityPaper.Degree.Phi_bump_eq_sum_sign,
      ``ExtendibilityPaper.Degree.Phi_bump_eq_zero_of_not_mem_range] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
