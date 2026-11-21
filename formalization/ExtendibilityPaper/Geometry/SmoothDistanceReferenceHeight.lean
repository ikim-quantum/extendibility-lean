import ExtendibilityPaper.Geometry.SmoothDistanceReferenceCrossing
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Constructed smooth crossing heights

The unique height is constructed on the actual smoothed-distance level.
At every base point it agrees locally with an ambient C∞ implicit function.
The reference kernel may be chosen arbitrarily small below the correction
kernel; no height, graph, or smoothness certificate is assumed.
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDistanceReference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S:Set E} (hS:IsCompact S) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w ρ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hρ:0<ρ) (hρw:ρ≤w/4096) (hη:0<η) (hηρ:η≤ρ)
  {f:E→ℝ} (hf:ContDiff ℝ ∞ f)
  (hvalue:∀z,|f z-infDist z S|≤11*ρ)
  (hder:∀z,f z=w→‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖≤(5/16:ℝ))

/-- The actual unique crossing in the explicit compact height interval. -/
def height (x:{x:E|smoothDistance S η hη x=w}) : Icc (-(32*ρ)) (32*ρ) :=
  ⟨(existsUnique_level hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x.property).choose,
    (existsUnique_level hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x.property).choose_spec.1.1⟩

theorem height_spec (x:{x:E|smoothDistance S η hη x=w}) :
    f (x.val+(height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val •
      SmoothLevel.normal (smoothDistance S η hη) x.val)=w :=
  (existsUnique_level hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x.property).choose_spec.1.2

theorem height_unique (x:{x:E|smoothDistance S η hη x=w}) {t:ℝ}
    (ht:t∈Icc (-(32*ρ)) (32*ρ))
    (he:f (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)=w) :
    (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val=t :=
  (existsUnique_level hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x.property).unique
    ⟨(height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).property,
      height_spec hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x⟩ ⟨ht,he⟩

/-- Both endpoints are excluded by the derived strict signs. -/
theorem height_mem_Ioo (x:{x:E|smoothDistance S η hη x=w}) :
    (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val∈
      Ioo (-(32*ρ)) (32*ρ) := by
  have ht := (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).property
  have he := height_spec hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x
  have hs := endpoint_signs hS R hreach hw hwR hρ hρw hη hηρ hvalue x.property
  constructor
  · exact lt_of_le_of_ne ht.1 (by intro h; rw [←h] at he; exact hs.1.ne he)
  · exact lt_of_le_of_ne ht.2 (by intro h; rw [h] at he; exact hs.2.ne he.symm)

/-- The constructed graph stays strictly inside the actual globally
injective normal strip of the smooth reference level. -/
theorem abs_height_lt_tube (x:{x:E|smoothDistance S η hη x=w}) :
    |(height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val|<w/128 :=
  (abs_lt.mpr (height_mem_Ioo hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x)).trans_le
    (by linarith)

/-- Closed-graph continuity uses the fixed compact interval of heights. -/
theorem continuous_height : Continuous (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder) := by
  apply continuous_of_isClosed_graph
  have he : (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder).graph =
      {p: {x:E|smoothDistance S η hη x=w} × Icc (-(32*ρ)) (32*ρ) |
        f (p.1.val+p.2.val • SmoothLevel.normal (smoothDistance S η hη) p.1.val)=w} := by
    ext p
    change height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder p.1=p.2 ↔
      f (p.1.val+p.2.val • SmoothLevel.normal (smoothDistance S η hη) p.1.val)=w
    constructor
    · intro h
      simpa only [h] using height_spec hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder p.1
    · intro h
      exact Subtype.ext (height_unique hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder p.1 p.2.property h)
  rw [he]
  have hn : Continuous (fun x:{x:E|smoothDistance S η hη x=w}=>
      SmoothLevel.normal (smoothDistance S η hη) x.val) :=
    ((contDiffOn_smoothDistance_normal hS R hreach hw hwR η hη (by linarith)).continuousOn.mono
      (smoothDistance_level_subset_openDistanceLevelBand hw η hη (by linarith))).domRestrict
  exact isClosed_eq (hf.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul (hn.comp continuous_fst)))) continuous_const

/-- The constructed height has an actual C∞ ambient local extension at
every point of the reference level, derived by the implicit-function theorem. -/
theorem exists_local_smooth_height (x:{x:E|smoothDistance S η hη x=w}) :
    ∃ ψ:E→ℝ,
      ψ x.val=(height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val ∧
      ContDiffAt ℝ ∞ ψ x.val ∧
      ∀ᶠ y in 𝓝 x.val, ∀ hy:smoothDistance S η hη y=w,
        (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder ⟨y,hy⟩).val=ψ y := by
  let t:ℝ := (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).val
  let n:E→E := SmoothLevel.normal (smoothDistance S η hη)
  let G:E×ℝ→ℝ := fun p=>f (p.1+p.2 • n p.1)
  have hη64 : η≤w/64 := by linarith
  have hxO := smoothDistance_level_subset_openDistanceLevelBand hw η hη hη64 x.property
  have hn : ContDiffAt ℝ ∞ n x.val :=
    (contDiffOn_smoothDistance_normal hS R hreach hw hwR η hη hη64).contDiffAt
      ((isOpen_openDistanceLevelBand S w).mem_nhds hxO)
  have hG : ContDiffAt ℝ ∞ G (x.val,t) := hf.contDiffAt.comp (x.val,t)
    (contDiffAt_fst.add (contDiffAt_snd.smul (hn.comp (x.val,t) contDiffAt_fst)))
  have hz : G (x.val,t)=w := height_spec hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x
  let c:ℝ := fderiv ℝ f (x.val+t • n x.val) (n x.val)
  have hc : 0<c := by
    have hh := crossing_derivative_ge hS R hreach hw hwR hρ hρw hη hηρ x.property
      (abs_le.mpr (height hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x).property)
      (hder _ hz)
    change (1/16:ℝ)≤c at hh
    linarith
  have hv : fderiv ℝ G (x.val,t) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := (hG.differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_const x.val t).prodMk (hasFDerivAt_id t))
    have hscalar := hasDerivAt_ray f hf x.val (n x.val) t
    have he := hcomp.unique hscalar.hasFDerivAt
    convert he using 1
    · ext
      simp
    · ext
      simp [c,mul_comm]
  have hinv : (fderiv ℝ G (x.val,t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g:=c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hv,smul_smul,hc.ne']
    · ext
      simp [hv,smul_smul,hc.ne']
  let ψ:E→ℝ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ x.val := hG.contDiffAt_implicitFunction (by simp) hinv
  have hψx : ψ x.val=t := hG.implicitFunction_apply_self (by simp) hinv
  refine ⟨ψ,hψx,hψ,?_⟩
  have hwide : ∀ᶠ y in 𝓝 x.val, ψ y∈Ioo (-(32*ρ)) (32*ρ) :=
    hψ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      rw [hψx]
      exact height_mem_Ioo hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder x))
  filter_upwards [hG.eventually_apply_implicitFunction (by simp) hinv,hwide] with y hy hyt
  intro hylevel
  apply height_unique hS R hreach hw hwR hρ hρw hη hηρ hf hvalue hder ⟨y,hylevel⟩
    (Ioo_subset_Icc_self hyt)
  exact hy.trans hz

end ExtendibilityPaper.Geometry.SmoothDistanceReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.height,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.height_spec,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.height_unique,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.height_mem_Ioo,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.abs_height_lt_tube,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.continuous_height,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.exists_local_smooth_height] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
