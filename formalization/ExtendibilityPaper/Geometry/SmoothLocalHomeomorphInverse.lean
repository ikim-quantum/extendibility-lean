import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth inverse from a genuine local inverse distance bound

The quantitative inverse bound forces the differential to be injective.
Equal finite dimension then supplies the derivative equivalence required
by the inverse function theorem. No differential-invertibility premise is
assumed, and the final inverse is the given partial homeomorphism's inverse.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace ExtendibilityPaper.Geometry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pointwise local inverse distance bound passes to every derivative
vector by directional difference quotients. -/
theorem HasFDerivAt.norm_le_mul_norm_of_local_inverse_bound
    {f : E→F} {A : E→L[ℝ]F} {x : E} (hf : HasFDerivAt f A x)
    {C : ℝ} (hbound : ∀ᶠp in 𝓝 x, dist p x≤C*dist (f p) (f x)) (v : E) :
    ‖v‖≤C*‖A v‖ := by
  have hline : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ => f (x+t•v)) (A v) 0 := by
    simpa only [Function.comp_def] using hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have ht : Tendsto (fun t : ℝ => x+t•v) (𝓝[>] 0) (𝓝 x) :=
    by simpa using hline.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hlim : Tendsto (fun t : ℝ => C*‖t⁻¹•(f (x+t•v)-f x)‖)
      (𝓝[>] 0) (𝓝 (C*‖A v‖)) := by
    simpa using hd.tendsto_slope_zero_right.norm.const_mul C
  apply ge_of_tendsto hlim
  filter_upwards [ht.eventually hbound,self_mem_nhdsWithin] with t htbound htpos
  have htpos : 0<t := htpos
  have hmul : t*‖v‖≤C*‖f (x+t•v)-f x‖ := by
    simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg htpos.le] using htbound
  calc
    ‖v‖=t⁻¹*(t*‖v‖) := by rw [←mul_assoc,inv_mul_cancel₀ htpos.ne',one_mul]
    _ ≤t⁻¹*(C*‖f (x+t•v)-f x‖) :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr htpos.le)
    _ =C*‖t⁻¹•(f (x+t•v)-f x)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      ring

/-- In particular, such a derivative has zero kernel. -/
theorem HasFDerivAt.injective_of_local_inverse_bound
    {f : E→F} {A : E→L[ℝ]F} {x : E} (hf : HasFDerivAt f A x)
    {C : ℝ} (hbound : ∀ᶠp in 𝓝 x, dist p x≤C*dist (f p) (f x)) :
    Function.Injective A := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hb := HasFDerivAt.norm_le_mul_norm_of_local_inverse_bound hf hbound v
  change A v=0 at hv
  rw [hv,norm_zero,mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- An actual partial homeomorphism has a smooth inverse when its smooth
forward map has a local quantitative inverse bound. Only equal finite
rank is required; there is no prescribed inner product or isometry. -/
theorem OpenPartialHomeomorph.contDiffOn_symm_of_local_inverse_bound
    (e : OpenPartialHomeomorph E F) (hrank : Module.finrank ℝ E=Module.finrank ℝ F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hbound : ∀x∈e.source, ∃C : ℝ,
      ∀ᶠp in 𝓝 x, dist p x≤C*dist (e p) (e x)) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  intro y hy
  have hx := e.map_target hy
  have hfx : ContDiffAt ℝ ∞ e (e.symm y) :=
    (hf _ hx).contDiffAt (e.open_source.mem_nhds hx)
  obtain ⟨C,hC⟩ := hbound _ hx
  have hd := hfx.differentiableAt (by simp)
  have hinj := HasFDerivAt.injective_of_local_inverse_bound hd.hasFDerivAt hC
  let A : E≃L[ℝ]F := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ e (e.symm y)).toLinearMap hinj hrank).toContinuousLinearEquiv
  have hA : HasFDerivAt e (A : E→L[ℝ]F) (e.symm y) := hd.hasFDerivAt
  exact (e.contDiffAt_symm hy hA hfx).contDiffWithinAt

/-- Convenient geometric form: a smooth partial homeomorphism between
spaces of equal finite dimension has a smooth inverse if that actual
inverse is locally Lipschitz on its target. -/
theorem OpenPartialHomeomorph.contDiffOn_symm_of_locally_lipschitz
    (e : OpenPartialHomeomorph E F) (hrank : Module.finrank ℝ E=Module.finrank ℝ F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hlip : ∀y∈e.target, ∃K : NNReal, ∃U∈𝓝 y, LipschitzOnWith K e.symm U) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  apply OpenPartialHomeomorph.contDiffOn_symm_of_local_inverse_bound e hrank hf
  intro x hx
  obtain ⟨K,U,hU,hLip⟩ := hlip (e x) (e.map_source hx)
  refine ⟨K,?_⟩
  filter_upwards [(e.continuousAt hx).eventually hU,e.open_source.mem_nhds hx] with p hpU hp
  have hh := hLip.dist_le_mul (e p) hpU (e x) (mem_of_mem_nhds hU)
  simpa only [e.left_inv hp,e.left_inv hx] using hh

/-- A neighborhood on the source with a two-point inverse distance bound
also supplies the smooth inverse, with no requirement that the bound be
uniform across different source points. -/
theorem OpenPartialHomeomorph.contDiffOn_symm_of_inverse_lipschitz_neighborhoods
    (e : OpenPartialHomeomorph E F) (hrank : Module.finrank ℝ E=Module.finrank ℝ F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hbound : ∀x∈e.source, ∃C : ℝ, ∃U∈𝓝 x,
      ∀p∈U, ∀q∈U, dist p q≤C*dist (e p) (e q)) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  apply OpenPartialHomeomorph.contDiffOn_symm_of_local_inverse_bound e hrank hf
  intro x hx
  obtain ⟨C,U,hU,hbound⟩ := hbound x hx
  refine ⟨C,?_⟩
  filter_upwards [hU] with p hp
  exact hbound p hp x (mem_of_mem_nhds hU)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.HasFDerivAt.norm_le_mul_norm_of_local_inverse_bound,
      ``ExtendibilityPaper.Geometry.HasFDerivAt.injective_of_local_inverse_bound,
      ``ExtendibilityPaper.Geometry.OpenPartialHomeomorph.contDiffOn_symm_of_local_inverse_bound,
      ``ExtendibilityPaper.Geometry.OpenPartialHomeomorph.contDiffOn_symm_of_locally_lipschitz,
      ``ExtendibilityPaper.Geometry.OpenPartialHomeomorph.contDiffOn_symm_of_inverse_lipschitz_neighborhoods] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
