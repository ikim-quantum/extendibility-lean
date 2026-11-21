import ExtendibilityPaper.SectionNine.MergingNativeRecutProfile
import ExtendibilityPaper.SectionNine.MergingNativeEndContactMaps

/-!
# Motions supported in a chart, and the vertical shear of a collar

General statements used to lower the cut of an end disk.

* `chartMotion e Sh`: for a chart `e` of the ambient space and a map `Sh` of
  the model space, the map of the ambient space which is `e ∘ Sh ∘ e⁻¹` on
  the target of `e` and the identity elsewhere. If `Sh` is smooth, injective
  with injective differential, maps the source of `e` to itself and is the
  identity off a compact subset of the source, then `chartMotion e Sh` is
  smooth and injective with injective differential on the whole ambient
  space (`contDiffAt_chartMotion`, `chartMotion_regular`,
  `chartMotion_injective`). No inverse of `Sh` is used.
* `recutShear ν k w ℓ`: the shear `(v,t) ↦ (v, t - ν v * recutDrop k w ℓ t)`
  of a product `H × ℝ`. For a smooth weight `0 ≤ ν ≤ 1` and `0 ≤ ℓ ≤ 7w/4` it
  is smooth and injective with injective differential, and it maps every
  vertical interval `(-η,η)` with `k + 4w < η` to itself.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

section Motion
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Classical in
/-- The motion of the ambient space which is `Sh` in the chart `e` and the
identity off its target. -/
def chartMotion (e : OpenPartialHomeomorph X Y) (Sh : X → X) (y : Y) : Y :=
  if y ∈ e.target then e (Sh (e.symm y)) else y

variable (e : OpenPartialHomeomorph X Y) (Sh : X → X)

theorem chartMotion_of_mem {y : Y} (hy : y ∈ e.target) :
    chartMotion e Sh y = e (Sh (e.symm y)) := by
  simp [chartMotion,hy]

theorem chartMotion_of_not_mem {y : Y} (hy : y ∉ e.target) : chartMotion e Sh y = y := by
  simp [chartMotion,hy]

theorem chartMotion_apply {p : X} (hp : p ∈ e.source) : chartMotion e Sh (e p) = e (Sh p) := by
  rw [chartMotion_of_mem e Sh (e.map_source hp),e.left_inv hp]

section Regular
variable {e Sh} (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
  (sSh : ContDiff ℝ ∞ Sh) (maps : MapsTo Sh e.source e.source)
  {K : Set X} (cK : IsCompact K) (subK : K ⊆ e.source) (fix : ∀ p, p ∉ K → Sh p = p)

include maps in
theorem chartMotion_mem_target {y : Y} (hy : y ∈ e.target) : chartMotion e Sh y ∈ e.target := by
  rw [chartMotion_of_mem e Sh hy]
  exact e.map_source (maps (e.map_target hy))

include cK subK fix in
/-- Off the target the motion is the identity on a neighborhood. -/
theorem chartMotion_eventually_id {y : Y} (hy : y ∉ e.target) :
    chartMotion e Sh =ᶠ[𝓝 y] id := by
  have compact : IsCompact (e '' K) := cK.image_of_continuousOn (e.continuousOn.mono subK)
  have out : y ∉ e '' K := fun ⟨p,hp,eq⟩ => hy (eq ▸ e.map_source (subK hp))
  filter_upwards [compact.isClosed.isOpen_compl.mem_nhds out] with z hz
  by_cases zt : z ∈ e.target
  · rw [chartMotion_of_mem e Sh zt]
    have notK : e.symm z ∉ K := fun h => hz ⟨e.symm z,h,e.right_inv zt⟩
    rw [fix _ notK,e.right_inv zt]
    rfl
  · rw [chartMotion_of_not_mem e Sh zt]
    rfl

theorem chartMotion_eventually_chart {y : Y} (hy : y ∈ e.target) :
    chartMotion e Sh =ᶠ[𝓝 y] fun z => e (Sh (e.symm z)) := by
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact chartMotion_of_mem e Sh hz

include se si sSh maps cK subK fix in
theorem contDiffAt_chartMotion (y : Y) : ContDiffAt ℝ ∞ (chartMotion e Sh) y := by
  by_cases hy : y ∈ e.target
  · have hp := e.map_target hy
    have inner : ContDiffAt ℝ ∞ (fun z => Sh (e.symm z)) y :=
      ContDiffAt.comp (g := Sh) (f := e.symm) y sSh.contDiffAt
        (si.contDiffAt (e.open_target.mem_nhds hy))
    have outer : ContDiffAt ℝ ∞ (fun z => e (Sh (e.symm z))) y :=
      ContDiffAt.comp (g := e) (f := fun z => Sh (e.symm z)) y
        (se.contDiffAt (e.open_source.mem_nhds (maps hp))) inner
    exact outer.congr_of_eventuallyEq (chartMotion_eventually_chart hy)
  · exact contDiffAt_id.congr_of_eventuallyEq (chartMotion_eventually_id cK subK fix hy)

include se si sSh maps cK subK fix in
theorem chartMotion_regular (immersion : ∀ p ∈ e.source, Injective (fderiv ℝ e p))
    (regSh : ∀ p, Injective (fderiv ℝ Sh p)) (y : Y) :
    Injective (fderiv ℝ (chartMotion e Sh) y) := by
  by_cases hy : y ∈ e.target
  · have hp := e.map_target hy
    rw [(chartMotion_eventually_chart hy).fderiv_eq]
    have dsymm : DifferentiableAt ℝ e.symm y :=
      (si.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have de : DifferentiableAt ℝ e (e.symm y) :=
      (se.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
    have dSh : DifferentiableAt ℝ Sh (e.symm y) := sSh.differentiable (by simp) _
    have de' : DifferentiableAt ℝ e (Sh (e.symm y)) :=
      (se.contDiffAt (e.open_source.mem_nhds (maps hp))).differentiableAt (by simp)
    have isymm : Injective (fderiv ℝ e.symm y) := by
      apply injective_fderiv_of_leftInverse (g := e) dsymm de
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact e.right_inv hz
    have first : Injective (fderiv ℝ (Sh ∘ e.symm) y) :=
      injective_fderiv_comp dSh dsymm (regSh _) isymm
    exact injective_fderiv_comp (f := Sh ∘ e.symm) (h := e) de' (dSh.comp y dsymm)
      (immersion _ (maps hp)) first
  · rw [(chartMotion_eventually_id cK subK fix hy).fderiv_eq,fderiv_id]
    exact fun _ _ h => h

include maps in
theorem chartMotion_injective (injSh : Injective Sh) : Injective (chartMotion e Sh) := by
  intro y y' eq
  by_cases hy : y ∈ e.target
  · by_cases hy' : y' ∈ e.target
    · rw [chartMotion_of_mem e Sh hy,chartMotion_of_mem e Sh hy'] at eq
      have same := injSh (e.injOn (maps (e.map_target hy)) (maps (e.map_target hy')) eq)
      rw [← e.right_inv hy,← e.right_inv hy',same]
    · have inT := chartMotion_mem_target maps hy
      rw [eq,chartMotion_of_not_mem e Sh hy'] at inT
      exact (hy' inT).elim
  · by_cases hy' : y' ∈ e.target
    · have inT := chartMotion_mem_target maps hy'
      rw [← eq,chartMotion_of_not_mem e Sh hy] at inT
      exact (hy inT).elim
    · rw [chartMotion_of_not_mem e Sh hy,chartMotion_of_not_mem e Sh hy'] at eq
      exact eq

end Regular
end Motion

section Shear
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The vertical shear by the drop profile, with weight `ν`. -/
def recutShear (ν : H → ℝ) (k w ℓ : ℝ) (p : H × ℝ) : H × ℝ :=
  (p.1,p.2 - ν p.1 * recutDrop k w ℓ p.2)

variable {ν : H → ℝ} {k w ℓ : ℝ}

theorem contDiff_recutShear (sν : ContDiff ℝ ∞ ν) : ContDiff ℝ ∞ (recutShear ν k w ℓ) :=
  contDiff_fst.prodMk (contDiff_snd.sub ((sν.comp contDiff_fst).mul
    ((contDiff_recutDrop k w ℓ).comp contDiff_snd)))

theorem recutShear_of_weight_zero {p : H × ℝ} (h : ν p.1 = 0) : recutShear ν k w ℓ p = p := by
  unfold recutShear
  rw [h,zero_mul,sub_zero]

theorem recutShear_of_drop_zero {p : H × ℝ} (h : recutDrop k w ℓ p.2 = 0) :
    recutShear ν k w ℓ p = p := by
  unfold recutShear
  rw [h,mul_zero,sub_zero]

section Bounds
variable (hw : 0 < w) (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w) (ν0 : ∀ v, 0 ≤ ν v)
  (ν1 : ∀ v, ν v ≤ 1)
include hw hk hℓ hℓw ν0 ν1

theorem recutShear_injective : Injective (recutShear ν k w ℓ) := by
  rintro ⟨v,t⟩ ⟨v',t'⟩ eq
  have e1 : v = v' := congrArg Prod.fst eq
  subst e1
  have e2 : t - ν v * recutDrop k w ℓ t = t' - ν v * recutDrop k w ℓ t' := congrArg Prod.snd eq
  rw [(recutShift_strictMono (k := k) hw hℓ hℓw (ν0 v) (ν1 v)).injective e2]

theorem recutShear_snd_le (p : H × ℝ) : (recutShear ν k w ℓ p).2 ≤ p.2 := by
  change p.2 - ν p.1 * recutDrop k w ℓ p.2 ≤ p.2
  linarith [mul_nonneg (ν0 p.1) (recutDrop_nonneg hw hk hℓ p.2)]

theorem recutShear_snd_ge (p : H × ℝ) : p.2 - ℓ ≤ (recutShear ν k w ℓ p).2 := by
  change p.2 - ℓ ≤ p.2 - ν p.1 * recutDrop k w ℓ p.2
  have h1 := recutDrop_le (k := k) (w := w) hℓ p.2
  have h2 := recutDrop_nonneg hw hk hℓ p.2
  nlinarith [mul_le_mul_of_nonneg_right (ν1 p.1) h2]

/-- The shear does not move a height below `-(k + 4w)` or above `k + 4w`,
and keeps the heights between them between them. -/
theorem recutShear_snd_mem_Icc {p : H × ℝ} (lo : -(k + 4*w) ≤ p.2) (hi : p.2 ≤ k + 4*w) :
    (recutShear ν k w ℓ p).2 ∈ Icc (-(k + 4*w)) (k + 4*w) := by
  refine ⟨?_,(recutShear_snd_le hw hk hℓ hℓw ν0 ν1 p).trans hi⟩
  have mono := (recutShift_strictMono (k := k) hw hℓ hℓw (ν0 p.1) (ν1 p.1)).monotone lo
  have base : -(k + 4*w) - ν p.1 * recutDrop k w ℓ (-(k + 4*w)) = -(k + 4*w) := by
    rw [recutDrop_of_le hw hk le_rfl,mul_zero,sub_zero]
  change -(k + 4*w) ≤ p.2 - ν p.1 * recutDrop k w ℓ p.2
  have mono' : -(k + 4*w) - ν p.1 * recutDrop k w ℓ (-(k + 4*w)) ≤
      p.2 - ν p.1 * recutDrop k w ℓ p.2 := mono
  linarith

theorem recutShear_snd_mem_Ioo {η : ℝ} (hη : k + 4*w < η) {p : H × ℝ} (hp : p.2 ∈ Ioo (-η) η) :
    (recutShear ν k w ℓ p).2 ∈ Ioo (-η) η := by
  refine ⟨?_,(recutShear_snd_le hw hk hℓ hℓw ν0 ν1 p).trans_lt hp.2⟩
  by_cases low : p.2 ≤ -(k + 4*w)
  · rw [recutShear_of_drop_zero (recutDrop_of_le hw hk low)]
    exact hp.1
  · have inside := recutShear_snd_mem_Icc hw hk hℓ hℓw ν0 ν1 (p := p) (lt_of_not_ge low).le
    by_cases high : p.2 ≤ k + 4*w
    · linarith [(inside high).1]
    · rw [recutShear_of_drop_zero (recutDrop_of_ge hw hk (lt_of_not_ge high).le)]
      exact hp.1

theorem recutShear_regular (sν : ContDiff ℝ ∞ ν) (p : H × ℝ) :
    Injective (fderiv ℝ (recutShear ν k w ℓ) p) := by
  have dν : HasFDerivAt (fun q : H × ℝ => ν q.1)
      ((fderiv ℝ ν p.1).comp (ContinuousLinearMap.fst ℝ H ℝ)) p :=
    ((sν.differentiable (by simp) p.1).hasFDerivAt).comp p hasFDerivAt_fst
  have dd : HasFDerivAt (fun q : H × ℝ => recutDrop k w ℓ q.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (recutSlope k w ℓ p.2)).comp
        (ContinuousLinearMap.snd ℝ H ℝ)) p :=
    ((hasDerivAt_recutDrop (k := k) (w := w) (ℓ := ℓ) p.2).hasFDerivAt).comp p hasFDerivAt_snd
  have second := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (dν.mul dd)
  have whole := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk second
  have eq : fderiv ℝ (recutShear ν k w ℓ) p = _ := whole.fderiv
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [eq] at hx
  have x1 : x.1 = 0 := congrArg Prod.fst hx
  have x2 := congrArg Prod.snd hx
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',sub_apply,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul,x1,map_zero,
    mul_zero,add_zero,Prod.snd_zero] at x2
  have slope := recutShift_slope_pos (k := k) hw hℓ hℓw (ν0 p.1) (ν1 p.1) p.2
  have factor : (1 - ν p.1 * recutSlope k w ℓ p.2) * x.2 = 0 := by linarith
  have x2' : x.2 = 0 := (mul_eq_zero.mp factor).resolve_left (by linarith)
  exact Prod.ext x1 x2'

end Bounds
end Shear

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.chartMotion_apply,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffAt_chartMotion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.chartMotion_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.chartMotion_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_recutShear,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShear_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShear_snd_mem_Icc,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShear_snd_mem_Ioo,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShear_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
