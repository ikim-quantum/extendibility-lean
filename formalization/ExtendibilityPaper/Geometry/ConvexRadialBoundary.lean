import ExtendibilityPaper.Geometry.SmoothSublevelFrontier
import ExtendibilityPaper.Geometry.StandardRoundedCylinder
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The actual positive radial boundary of a compact convex sublevel

The radius is constructed from the gauge. Smoothness is proved by the
implicit-function theorem with the genuine radial derivative. The radial
transversality input is intended to be discharged by convex-function support
inequalities, rather than by assuming a smooth radial parametrization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.ConvexRadialBoundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The positive boundary radius, defined independently of regularity proofs. -/
def radius (f : E → ℝ) (v : E) : ℝ := (gauge {x | f x≤0} v)⁻¹

variable {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hconv : Convex ℝ {x | f x≤0}) (hcompact : IsCompact {x | f x≤0}) (hzero : f 0<0)

omit [CompleteSpace E] in
include hf hzero in
private theorem sublevel_nhds : {x | f x≤0}∈𝓝 (0:E) :=
  Filter.mem_of_superset ((isOpen_lt hf.continuous continuous_const).mem_nhds hzero)
    (fun x hx => (show f x<0 from hx).le)

include hf hcompact hzero

omit [CompleteSpace E] in
theorem radius_pos {v : E} (hv : v≠0) : 0<radius f v := by
  apply inv_pos.mpr
  exact (gauge_pos (absorbent_nhds_zero (sublevel_nhds hf hzero)) (hcompact.isVonNBounded (𝕜:=ℝ))).mpr hv

include hconv

omit [CompleteSpace E] in
theorem continuousAt_radius {v : E} (hv : v≠0) : ContinuousAt (radius f) v :=
  ((continuous_gauge hconv (sublevel_nhds hf hzero)).continuousAt).inv₀
    (ne_of_gt (gauge_pos (absorbent_nhds_zero (sublevel_nhds hf hzero)) (hcompact.isVonNBounded (𝕜:=ℝ)) |>.mpr hv))

omit [CompleteSpace E] in
theorem radius_mem_level {v : E} (hv : v≠0) : f (radius f v • v)=0 := by
  have hp := radius_pos hf hcompact hzero hv
  have hg : gauge {x | f x≤0} (radius f v • v)=1 := by
    rw [gauge_smul_of_nonneg hp.le]
    exact inv_mul_cancel₀ (inv_pos.mp hp).ne'
  exact frontier_le_subset_eq hf.continuous continuous_const
    ((gauge_eq_one_iff_mem_frontier hconv (sublevel_nhds hf hzero)).mp hg)

variable (hrad : ∀ x, f x=0 → 0<(fderiv ℝ f x) x)

include hrad

omit hf hconv hcompact hzero [CompleteSpace E] in
private theorem regular (x : E) (hx : f x=0) : fderiv ℝ f x≠0 := by
  intro he
  have hh := hrad x hx
  rw [he,zero_apply] at hh
  exact lt_irrefl _ hh

omit hcompact [CompleteSpace E] in
/-- Every positive scalar reaching the literal zero level is the constructed radius. -/
theorem radius_unique {v : E} {t : ℝ} (ht : 0<t) (hlevel : f (t • v)=0) : t=radius f v := by
  have hx : t • v ∈ frontier {x | f x≤0} := by
    rw [SmoothLevel.frontier_closedSublevel hf.continuous (regular hrad)]
    exact hlevel
  have hg := (gauge_eq_one_iff_mem_frontier hconv (sublevel_nhds hf hzero)).mpr hx
  rw [gauge_smul_of_nonneg ht.le] at hg
  change t*gauge {x | f x≤0} v=1 at hg
  have hg0 : gauge {x | f x≤0} v≠0 := by intro he; rw [he,mul_zero] at hg; norm_num at hg
  simpa only [one_div,radius] using (eq_div_iff hg0).mpr hg

/-- Smoothness of the actual gauge radius away from zero follows from the
radial implicit-function theorem, not from a gauge smoothness assumption. -/
theorem contDiffAt_radius {v : E} (hv : v≠0) : ContDiffAt ℝ ∞ (radius f) v := by
  let r := radius f v
  have hr : 0<r := radius_pos hf hcompact hzero hv
  let F : E×ℝ → ℝ := fun p => f (p.2 • p.1)
  let p₀ : E×ℝ := (v,r)
  have hF : ContDiffAt ℝ ∞ F p₀ :=
    hf.contDiffAt.comp p₀ (contDiffAt_snd.smul contDiffAt_fst)
  have hlevel : F p₀=0 := radius_mem_level hf hconv hcompact hzero hv
  let c := (fderiv ℝ f (r • v)) v
  have hc : 0<c := by
    have hh := hrad (r • v) hlevel
    rw [map_smul] at hh
    change 0<r*c at hh
    exact (mul_pos_iff_of_pos_left hr).mp hh
  have hFd : fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ E ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hd := (hf.differentiable (by simp) (r • v)).hasFDerivAt.comp p₀
      (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x:=p₀)).smul
        ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt (x:=p₀)))
    change HasFDerivAt F _ p₀ at hd
    rw [hd.fderiv]
    ext
    simp [p₀,c,ContinuousLinearMap.comp_apply]
  have hinv : (fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g:=c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hFd,smul_smul,hc.ne']
    · ext
      simp [hFd,smul_smul,hc.ne']
  let ψ : E → ℝ := hF.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ v := hF.contDiffAt_implicitFunction (by simp) hinv
  have hpair : Tendsto (fun u => (u,radius f u)) (𝓝 v) (𝓝 p₀) :=
    continuousAt_id.prodMk (continuousAt_radius hf hconv hcompact hzero hv)
  have he : ψ =ᶠ[𝓝 v] radius f := by
    filter_upwards [hpair (hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv),
      isOpen_compl_singleton.mem_nhds hv] with u hu hu0
    apply hu.mp
    rw [hlevel]
    exact radius_mem_level hf hconv hcompact hzero hu0
  exact hψ.congr_of_eventuallyEq he.symm
omit hconv hrad in
/-- For an actual smooth convex function, radial transversality is derived
from convexity and the strict interior value at zero. -/
theorem contDiffAt_radius_of_convex (hc : ConvexOn ℝ univ f)
    {v : E} (hv : v≠0) : ContDiffAt ℝ ∞ (radius f) v := by
  have hK : Convex ℝ {x | f x≤0} := by simpa using hc.convex_le 0
  exact contDiffAt_radius hf hK hcompact hzero
    (fun x hx => convex_zeroLevel_radial_pos hc hzero hx (hf.differentiable (by simp) x)) hv

omit hconv hrad [CompleteSpace E] in
/-- The complete positive radial solution exists uniquely for every nonzero
direction, using only smoothness, convexity, compactness and f(0)<0. -/
theorem existsUnique_positive_radius_of_convex (hc : ConvexOn ℝ univ f)
    {v : E} (hv : v≠0) : ∃! t : ℝ, 0<t ∧ f (t • v)=0 := by
  have hK : Convex ℝ {x | f x≤0} := by simpa using hc.convex_le 0
  have hradial := fun x hx => convex_zeroLevel_radial_pos hc hzero hx (hf.differentiable (by simp) x)
  refine ⟨radius f v,⟨radius_pos hf hcompact hzero hv,
    radius_mem_level hf hK hcompact hzero hv⟩,?_⟩
  intro t ht
  exact radius_unique hf hK hzero hradial ht.1 ht.2

omit hconv hrad in
/-- Smoothness on all nonzero directions includes the entire unit sphere;
there is no independently selected local radius on different charts. -/
theorem contDiffOn_radius_of_convex (hc : ConvexOn ℝ univ f) :
    ContDiffOn ℝ ∞ (radius f) {v | v≠0} :=
  fun _ hv => (contDiffAt_radius_of_convex hf hcompact hzero hc hv).contDiffWithinAt

omit hf hconv hcompact hzero hrad [CompleteSpace E] in
/-- Exact positive homogeneity of the constructed gauge radius. -/
theorem radius_smul {c : ℝ} (hc : 0<c) (v : E) :
    radius f (c • v)=c⁻¹*radius f v := by
  unfold radius
  rw [gauge_smul_of_nonneg hc.le]
  simp only [smul_eq_mul,mul_inv_rev,mul_comm]

omit hrad [CompleteSpace E] in
/-- Literal ray membership, including the closed outer endpoint. -/
theorem ray_mem_sublevel_iff {v : E} (hv : v≠0) {t : ℝ} (ht : 0≤t) :
    f (t • v)≤0 ↔ t≤radius f v := by
  have hgpos := (gauge_pos (absorbent_nhds_zero (sublevel_nhds hf hzero))
    (hcompact.isVonNBounded (𝕜:=ℝ))).mpr hv
  have he := gauge_le_one_iff_mem_closure hconv (sublevel_nhds hf hzero) (x:=t • v)
  rw [(isClosed_le hf.continuous continuous_const).closure_eq,gauge_smul_of_nonneg ht] at he
  change t*gauge {x | f x≤0} v≤1 ↔ f (t • v)≤0 at he
  rw [← he]
  change t*gauge {x | f x≤0} v≤1 ↔ t≤(gauge {x | f x≤0} v)⁻¹
  rw [← one_div,le_div_iff₀ hgpos]

omit hconv hrad [CompleteSpace E] in
/-- A single positive lower radius works for every unit direction. It is
constructed from the genuine interior neighborhood of zero. -/
theorem exists_uniform_radius_lower : ∃ c : ℝ, 0<c ∧
    ∀ v : E, ‖v‖=1 → c≤radius f v := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (sublevel_nhds hf hzero)
  refine ⟨ε/2,by positivity,?_⟩
  intro v hv
  have hv0 : v≠0 := by intro he; rw [he,norm_zero] at hv; norm_num at hv
  have hgpos := (gauge_pos (absorbent_nhds_zero (sublevel_nhds hf hzero))
    (hcompact.isVonNBounded (𝕜:=ℝ))).mpr hv0
  have hmem : (ε/2) • v ∈ {x | f x≤0} := by
    apply hball
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hv,mul_one]
    linarith
  have hle := gauge_le_one_of_mem hmem
  rw [gauge_smul_of_nonneg (by positivity)] at hle
  change ε/2≤(gauge {x | f x≤0} v)⁻¹
  rw [← one_div,le_div_iff₀ hgpos]
  exact hle

end ExtendibilityPaper.Geometry.ConvexRadialBoundary

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConvexRadialBoundary.radius_smul,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.ray_mem_sublevel_iff,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.exists_uniform_radius_lower,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.radius_pos,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.radius_mem_level,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.radius_unique,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.contDiffAt_radius,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.existsUnique_positive_radius_of_convex,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.contDiffOn_radius_of_convex] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
