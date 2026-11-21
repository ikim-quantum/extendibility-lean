import ExtendibilityPaper.Geometry.SmoothLevelGraphIsotopy
import ExtendibilityPaper.Geometry.RegularLevelNormalSides
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# One step of a regular-level isotopy

Let `f` be a globally `C∞` function with compact regular zero level, an
injective normal tube of radius `r` and the matching curvature bound. Let `g`
be `C∞` along the normal fibers of that tube, strictly increasing on every
fiber, with a sign change inside `[-ρ,ρ]`, `ρ ≤ r/4`. Then every fiber crosses
the zero set of `g` exactly once, the crossing height is continuous and locally
the restriction of an ambient `C∞` function, and the graph isotopy of the level
of `f` carries the closed sublevel of `f` onto any set which is the sublevel of
`g` on the tube and agrees with the sublevel of `f` off the tube.

No isotopy, crossing, or height is assumed; they are constructed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.LevelStep
open Geometry Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The hypotheses of one step. -/
structure Data (f g : E → ℝ) (r ρ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : IsCompact {x | f x = 0}
  regular : ∀ x, f x = 0 → 0 < ‖fderiv ℝ f x‖
  hr : 0 < r
  tube : InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x = 0} → E)
    (fun x => normal f x.val)) (univ ×ˢ Ioo (-r) r)
  curv : ∀ x, f x = 0 → r * ‖fderiv ℝ (normal f) x‖ ≤ 1
  hρ : 0 ≤ ρ
  hρr : ρ ≤ r/4
  target_smooth : ∀ x, f x = 0 → ∀ t, |t| < r → ContDiffAt ℝ ∞ g (x + t • normal f x)
  mono : ∀ x, f x = 0 → ∀ t, |t| < r → 0 < fderiv ℝ g (x + t • normal f x) (normal f x)
  sign : ∀ x, f x = 0 → g (x - ρ • normal f x) ≤ 0 ∧ 0 ≤ g (x + ρ • normal f x)

variable {f g : E → ℝ} {r ρ : ℝ} (D : Data f g r ρ)
include D

theorem rho_lt : ρ < r := by linarith [D.hr,D.hρr]

theorem hasDerivAt_fiber {x : E} (hx : f x = 0) {t : ℝ} (ht : |t| < r) :
    HasDerivAt (fun s : ℝ => g (x + s • normal f x))
      (fderiv ℝ g (x + t • normal f x) (normal f x)) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • normal f x) (normal f x) t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const (normal f x)).const_add x
  simpa only [Function.comp_def] using
    ((D.target_smooth x hx t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl

/-- The target function is strictly increasing on every normal fiber. -/
theorem strictMonoOn_fiber {x : E} (hx : f x = 0) :
    StrictMonoOn (fun s : ℝ => g (x + s • normal f x)) (Ioo (-r) r) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    exact (hasDerivAt_fiber D hx (abs_lt.mpr ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(hasDerivAt_fiber D hx (abs_lt.mpr ht)).deriv]
    exact D.mono x hx t (abs_lt.mpr ht)

theorem exists_crossing {x : E} (hx : f x = 0) :
    ∃ t ∈ Icc (-ρ) ρ, g (x + t • normal f x) = 0 := by
  have hρr := rho_lt D
  have hcont : ContinuousOn (fun s : ℝ => g (x + s • normal f x)) (Icc (-ρ) ρ) := fun t ht =>
    (hasDerivAt_fiber D hx (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).continuousAt.continuousWithinAt
  have hs := D.sign x hx
  have hmem : (0:ℝ) ∈ Icc (g (x + (-ρ) • normal f x)) (g (x + ρ • normal f x)) := by
    rw [neg_smul,← sub_eq_add_neg]
    exact ⟨hs.1,hs.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by linarith [D.hρ]) hcont hmem
  exact ⟨t,ht,he⟩

/-- The unique crossing height of each fiber. -/
def height (x : {x : E // f x = 0}) : Icc (-ρ) ρ :=
  ⟨(exists_crossing D x.property).choose,(exists_crossing D x.property).choose_spec.1⟩

theorem height_spec (x : {x : E // f x = 0}) :
    g (x.val + (height D x).val • normal f x.val) = 0 :=
  (exists_crossing D x.property).choose_spec.2

theorem abs_height_lt (x : {x : E // f x = 0}) : |(height D x).val| < r := by
  have h := (height D x).property
  have hρr := rho_lt D
  exact abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem abs_height_le (x : {x : E // f x = 0}) : |(height D x).val| ≤ r/4 := by
  have h := (height D x).property
  exact abs_le.mpr ⟨by linarith [h.1,D.hρr],by linarith [h.2,D.hρr]⟩

theorem height_unique (x : {x : E // f x = 0}) {t : ℝ} (ht : |t| < r)
    (he : g (x.val + t • normal f x.val) = 0) : (height D x).val = t :=
  (strictMonoOn_fiber D x.property).injOn (abs_lt.mp (abs_height_lt D x)) (abs_lt.mp ht)
    ((height_spec D x).trans he.symm)

/-- On every fiber the target sublevel is the part below the crossing. -/
theorem fiber_le_iff (x : {x : E // f x = 0}) {t : ℝ} (ht : |t| < r) :
    g (x.val + t • normal f x.val) ≤ 0 ↔ t ≤ (height D x).val := by
  have h := (strictMonoOn_fiber D x.property).le_iff_le (abs_lt.mp ht)
    (abs_lt.mp (abs_height_lt D x))
  simp only [height_spec D x] at h
  exact h

theorem continuous_levelNormal :
    Continuous (fun x : {x : E // f x = 0} => normal f x.val) :=
  continuous_iff_continuousAt.mpr fun x =>
    (contDiffAt_normal D.smooth (D.regular x.val x.property)).continuousAt.comp
      continuous_subtype_val.continuousAt

theorem continuous_height : Continuous (height D) := by
  apply continuous_of_isClosed_graph
  have he : (height D).graph =
      {p : {x : E // f x = 0} × Icc (-ρ) ρ | g (p.1.val + p.2.val • normal f p.1.val) = 0} := by
    ext p
    change height D p.1 = p.2 ↔ g (p.1.val + p.2.val • normal f p.1.val) = 0
    constructor
    · intro h
      simpa only [h] using height_spec D p.1
    · intro h
      have hρr := rho_lt D
      exact Subtype.ext (height_unique D p.1
        (abs_lt.mpr ⟨by linarith [p.2.property.1],by linarith [p.2.property.2]⟩) h)
  rw [he]
  have hinner : Continuous (fun p : {x : E // f x = 0} × Icc (-ρ) ρ =>
      p.1.val + p.2.val • normal f p.1.val) :=
    (continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul
        ((continuous_levelNormal D).comp continuous_fst))
  have hΓ : Continuous (fun p : {x : E // f x = 0} × Icc (-ρ) ρ =>
      g (p.1.val + p.2.val • normal f p.1.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hρr := rho_lt D
    exact ContinuousAt.comp (g := g)
      (f := fun p : {x : E // f x = 0} × Icc (-ρ) ρ => p.1.val + p.2.val • normal f p.1.val)
      (D.target_smooth p.1.val p.1.property p.2.val
        (abs_lt.mpr ⟨by linarith [p.2.property.1],by linarith [p.2.property.2]⟩)).continuousAt
      hinner.continuousAt
  exact isClosed_singleton.preimage hΓ

/-- The crossing height is locally the restriction of an ambient `C∞`
function, by the implicit function theorem. -/
theorem exists_local_smooth_height (x : {x : E // f x = 0}) :
    ∃ ψ : E → ℝ, ψ x.val = (height D x).val ∧ ContDiffAt ℝ ∞ ψ x.val ∧
      ∀ᶠ y in 𝓝 x.val, ∀ hy : f y = 0, (height D ⟨y,hy⟩).val = ψ y := by
  let t : ℝ := (height D x).val
  have ht : |t| < r := abs_height_lt D x
  let G : E × ℝ → ℝ := fun p => g (p.1 + p.2 • normal f p.1)
  have hn : ContDiffAt ℝ ∞ (normal f) x.val := contDiffAt_normal D.smooth (D.regular x.val x.property)
  have hG : ContDiffAt ℝ ∞ G (x.val,t) := (D.target_smooth x.val x.property t ht).comp (x.val,t)
    (contDiffAt_fst.add (contDiffAt_snd.smul (hn.comp (x.val,t) contDiffAt_fst)))
  have hz : G (x.val,t) = 0 := height_spec D x
  let c : ℝ := fderiv ℝ g (x.val + t • normal f x.val) (normal f x.val)
  have hc : 0 < c := D.mono x.val x.property t ht
  have hv : fderiv ℝ G (x.val,t) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := (hG.differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_const x.val t).prodMk (hasFDerivAt_id t))
    have hscalar := hasDerivAt_fiber D x.property ht
    have he := hcomp.unique hscalar.hasFDerivAt
    convert he using 1
    · ext
      simp
    · ext
      simp [c,mul_comm]
  have hinv : (fderiv ℝ G (x.val,t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hv,smul_smul,hc.ne']
    · ext
      simp [hv,smul_smul,hc.ne']
  let ψ : E → ℝ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ x.val := hG.contDiffAt_implicitFunction (by simp) hinv
  have hψx : ψ x.val = t := hG.implicitFunction_apply_self (by simp) hinv
  refine ⟨ψ,hψx,hψ,?_⟩
  have hwide : ∀ᶠ y in 𝓝 x.val, ψ y ∈ Ioo (-r) r :=
    hψ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hψx]; exact abs_lt.mp ht))
  filter_upwards [hG.eventually_apply_implicitFunction (by simp) hinv,hwide] with y hy hyt
  intro hylevel
  exact height_unique D ⟨y,hylevel⟩ (abs_lt.mpr hyt) (hy.trans hz)

/-- The graph isotopy of one step. -/
def isotopy (u : ℝ) : E ≃ₘ[ℝ] E :=
  graphIsotopy D.smooth D.compact D.regular D.hr D.tube (fun x => (height D x).val)
    (continuous_subtype_val.comp (continuous_height D)) (abs_height_le D) D.curv
    (exists_local_smooth_height D) u

theorem contDiff_isotopy : ContDiff ℝ ∞ (fun p : ℝ × E => isotopy D p.1 p.2) :=
  contDiff_graphIsotopy _ _ _ _ _ _ _ _ _ _

theorem isotopy_zero (z : E) : isotopy D 0 z = z := graphIsotopy_zero _ _ _ _ _ _ _ _ _ _ z

theorem isotopy_fixed (u : ℝ) {z : E} (hz : z ∉ cthickening (5*r/8) {x | f x = 0}) :
    isotopy D u z = z := graphIsotopy_fixed _ _ _ _ _ _ _ _ _ _ u hz

theorem isotopy_one_offset (x : {x : E // f x = 0}) {t : ℝ} (ht : |t| < r) :
    isotopy D 1 (x.val + t • normal f x.val) =
      x.val + SmoothNormalReparametrization.reparametrize (half_pos D.hr) (height D x).val t •
        normal f x.val := by
  rw [isotopy,graphIsotopy_apply,graphMotion_apply_offset _ _ _ _ _ _ _ _ x t ht]
  simp only [Real.smoothTransition.one,one_mul]

/-- The time-one map fixes every point all of whose nearby level points are
already zeros of the target function. -/
theorem isotopy_one_fixed {z : E} (hz : ∀ x, f x = 0 → dist z x < r → g x = 0) :
    isotopy D 1 z = z := by
  by_cases hzt : z ∈ thickening r {x | f x = 0}
  · obtain ⟨hc1,hc2,hc3⟩ := nearestNormalCoordinates_spec D.smooth D.compact D.regular hzt
    set c := nearestNormalCoordinates D.compact r z with hc
    have hzeq : c.1 + c.2 • normal f c.1 = z := congrArg Prod.fst hc3
    let x : {x : E // f x = 0} := ⟨c.1,hc1⟩
    have hdist : dist z c.1 < r := by
      rw [← hzeq,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_normal f (D.regular c.1 hc1),
        mul_one,Real.norm_eq_abs]
      exact hc2
    have hgx : g (x.val + (0:ℝ) • normal f x.val) = 0 := by
      rw [zero_smul,add_zero]
      exact hz c.1 hc1 hdist
    have hheight : (height D x).val = 0 :=
      height_unique D x (by rw [abs_zero]; exact D.hr) hgx
    rw [← hzeq]
    change isotopy D 1 (x.val + c.2 • normal f x.val) = x.val + c.2 • normal f x.val
    rw [isotopy_one_offset D x hc2,hheight,
      SmoothNormalReparametrization.reparametrize_zero_height]
  · exact isotopy_fixed D 1 fun h =>
      hzt (cthickening_subset_thickening' D.hr (by linarith [D.hr]) _ h)

/-- The time-one map sends the closed sublevel of `f` onto any set which is
the sublevel of `g` on the tube and agrees with the sublevel of `f` off it. -/
theorem isotopy_one_mem_iff {T' : Set E}
    (htube : ∀ x, f x = 0 → ∀ t, |t| < r →
      (x + t • normal f x ∈ T' ↔ g (x + t • normal f x) ≤ 0))
    (hfar : ∀ z, z ∉ thickening r {x | f x = 0} → (z ∈ T' ↔ f z ≤ 0)) (z : E) :
    isotopy D 1 z ∈ T' ↔ f z ≤ 0 := by
  by_cases hz : z ∈ thickening r {x | f x = 0}
  · obtain ⟨hc1,hc2,hc3⟩ := nearestNormalCoordinates_spec D.smooth D.compact D.regular hz
    set c := nearestNormalCoordinates D.compact r z with hc
    have hzeq : c.1 + c.2 • normal f c.1 = z := congrArg Prod.fst hc3
    let x : {x : E // f x = 0} := ⟨c.1,hc1⟩
    have hbound : |(height D x).val| ≤ r/2/2 := by
      have := abs_height_le D x
      linarith
    have ht' : |SmoothNormalReparametrization.reparametrize (half_pos D.hr) (height D x).val c.2| < r :=
      (SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le (half_pos D.hr)
        (height D x).val hbound (by linarith [D.hr]) c.2).mpr hc2
    have hside : f (x.val + c.2 • normal f x.val) ≤ 0 ↔ c.2 ≤ 0 :=
      normal_offset_le_iff D.smooth (fun y => D.regular y.val y.property) D.hr D.tube x c.2 hc2
    rw [← hzeq]
    change isotopy D 1 (x.val + c.2 • normal f x.val) ∈ T' ↔ f (x.val + c.2 • normal f x.val) ≤ 0
    rw [isotopy_one_offset D x hc2,htube x.val x.property _ ht',fiber_le_iff D x ht',
      SmoothNormalReparametrization.reparametrize_le_height_iff (half_pos D.hr) _ hbound,hside]
  · have hz' : z ∉ cthickening (5*r/8) {x | f x = 0} := fun h =>
      hz (cthickening_subset_thickening' D.hr (by linarith [D.hr]) _ h)
    rw [isotopy_fixed D 1 hz']
    exact hfar z hz

theorem isotopy_one_image {T' : Set E}
    (htube : ∀ x, f x = 0 → ∀ t, |t| < r →
      (x + t • normal f x ∈ T' ↔ g (x + t • normal f x) ≤ 0))
    (hfar : ∀ z, z ∉ thickening r {x | f x = 0} → (z ∈ T' ↔ f z ≤ 0)) :
    isotopy D 1 '' {z | f z ≤ 0} = T' := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (isotopy_one_mem_iff D htube hfar z).mpr hz
  · intro hw
    refine ⟨(isotopy D 1).symm w,?_,(isotopy D 1).apply_symm_apply w⟩
    apply (isotopy_one_mem_iff D htube hfar _).mp
    rwa [(isotopy D 1).apply_symm_apply w]

end ExtendibilityPaper.SectionNine.StandardMerging.LevelStep

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.strictMonoOn_fiber,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.continuous_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.exists_local_smooth_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.contDiff_isotopy,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.isotopy_one_fixed,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.isotopy_one_mem_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.isotopy_one_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
