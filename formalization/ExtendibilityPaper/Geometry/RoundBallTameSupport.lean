import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# A genuine radial collar on the closed unit ball

The inverse is computed by norm and normalized vector on the punctured ball.
The maps are totalized outside their open source and target only to satisfy
the `OpenPartialHomeomorph` interface; all collar identities hold on their
specified domains.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundBall.RadialCollar

variable {E : Type*} [NormedAddCommGroup E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1
abbrev Ball (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0 : E) 1

def depth (p : Sphere E × EuclideanHalfSpace 1) : ℝ := p.2.val 0

theorem depth_nonneg (p : Sphere E × EuclideanHalfSpace 1) : 0 ≤ depth p := p.2.property

theorem norm_sphere (n : Sphere E) : ‖(n : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

theorem norm_ball_le (x : Ball E) : ‖(x : E)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.property

def radialScale (r : ℝ) (p : Sphere E × EuclideanHalfSpace 1) : ℝ :=
  max (1 - depth p / r) 0

theorem radialScale_mem {r : ℝ} (hr : 0 < r) (p : Sphere E × EuclideanHalfSpace 1) :
    radialScale r p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have := div_nonneg (depth_nonneg p) hr.le
  linarith

theorem radialScale_of_lt {r : ℝ} (hr : 0 < r) {p : Sphere E × EuclideanHalfSpace 1}
    (hp : depth p < r) : radialScale r p = 1 - depth p / r := by
  apply max_eq_left
  have := (div_lt_one hr).mpr hp
  linarith

theorem radialScale_pos {r : ℝ} (hr : 0 < r) {p : Sphere E × EuclideanHalfSpace 1}
    (hp : depth p < r) : 0 < radialScale r p := by
  rw [radialScale_of_lt hr hp]
  exact sub_pos.mpr ((div_lt_one hr).mpr hp)

variable [NormedSpace ℝ E]

def forward (r : ℝ) (hr : 0 < r) (p : Sphere E × EuclideanHalfSpace 1) : Ball E :=
  ⟨radialScale r p • (p.1 : E), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_sphere, mul_one,
      abs_of_nonneg (radialScale_mem hr p).1]
    exact (radialScale_mem hr p).2⟩

@[simp] theorem norm_forward (r : ℝ) (hr : 0 < r) (p : Sphere E × EuclideanHalfSpace 1) :
    ‖(forward r hr p : E)‖ = radialScale r p := by
  rw [forward, norm_smul, Real.norm_eq_abs, norm_sphere, mul_one,
    abs_of_nonneg (radialScale_mem hr p).1]

/-- The arbitrary value at zero is irrelevant on the collar target. -/
def direction (n₀ : Sphere E) (x : E) : Sphere E := by
  classical
  exact if hx : x = 0 then n₀ else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem direction_of_ne (n₀ : Sphere E) {x : E} (hx : x ≠ 0) :
    (direction n₀ x : E) = ‖x‖⁻¹ • x := by simp only [direction, dite_eq_right hx]

def backward (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) (x : Ball E) :
    Sphere E × EuclideanHalfSpace 1 :=
  (direction n₀ x, ⟨WithLp.toLp 2 (fun _ => r * (1 - ‖(x : E)‖)),
    mul_nonneg hr.le (sub_nonneg.mpr (norm_ball_le x))⟩)

@[simp] theorem depth_backward (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) (x : Ball E) :
    depth (backward n₀ r hr x) = r * (1 - ‖(x : E)‖) := rfl

theorem backward_mem_source (n₀ : Sphere E) (r : ℝ) (hr : 0 < r)
    {x : Ball E} (hx : (x : E) ≠ 0) : depth (backward n₀ r hr x) < r := by
  rw [depth_backward]
  have hn : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx
  nlinarith

theorem forward_mem_target (r : ℝ) (hr : 0 < r)
    {p : Sphere E × EuclideanHalfSpace 1} (hp : depth p < r) :
    (forward r hr p : E) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_forward]
  exact (radialScale_pos hr hp).ne'

theorem backward_forward (n₀ : Sphere E) (r : ℝ) (hr : 0 < r)
    {p : Sphere E × EuclideanHalfSpace 1} (hp : depth p < r) :
    backward n₀ r hr (forward r hr p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    rw [backward, direction_of_ne n₀ (forward_mem_target r hr hp), norm_forward]
    change (radialScale r p)⁻¹ • (radialScale r p • (p.1 : E)) = _
    rw [smul_smul, inv_mul_cancel₀ (radialScale_pos hr hp).ne', one_smul]
  · apply EuclideanHalfSpace.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change r * (1 - ‖(forward r hr p : E)‖) = depth p
    rw [norm_forward, radialScale_of_lt hr hp]
    field_simp
    ring

theorem forward_backward (n₀ : Sphere E) (r : ℝ) (hr : 0 < r)
    {x : Ball E} (hx : (x : E) ≠ 0) : forward r hr (backward n₀ r hr x) = x := by
  apply Subtype.ext
  have hs : radialScale r (backward n₀ r hr x) = ‖(x : E)‖ := by
    rw [radialScale_of_lt hr (backward_mem_source n₀ r hr hx), depth_backward]
    field_simp
    ring
  change radialScale r (backward n₀ r hr x) • (direction n₀ x : E) = (x : E)
  rw [hs, direction_of_ne n₀ hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

omit [NormedSpace ℝ E] in
theorem continuous_depth : Continuous (depth : Sphere E × EuclideanHalfSpace 1 → ℝ) := by
  unfold depth
  fun_prop

theorem continuous_forward (r : ℝ) (hr : 0 < r) : Continuous (forward (E := E) r hr) := by
  apply Continuous.subtype_mk
  apply Continuous.smul
  · exact (continuous_const.sub (continuous_depth.div_const r)).max continuous_const
  · exact continuous_subtype_val.comp continuous_fst

theorem continuousOn_direction (n₀ : Sphere E) :
    ContinuousOn (direction n₀) {x : E | x ≠ 0} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.subtype_mk
  have he : (fun x : {x : E // x ≠ 0} => (direction n₀ x.val : E)) =
      (fun x : {x : E // x ≠ 0} => ‖x.val‖⁻¹ • x.val) := by
    funext x
    exact direction_of_ne n₀ x.property
  change Continuous (fun x : {x : E // x ≠ 0} => (direction n₀ x.val : E))
  rw [he]
  exact (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
    continuous_subtype_val

theorem continuousOn_backward (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) :
    ContinuousOn (backward n₀ r hr) {x : Ball E | (x : E) ≠ 0} := by
  apply ContinuousOn.prodMk
  · exact (continuousOn_direction n₀).comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  · have hc : Continuous (fun x : Ball E =>
        (⟨WithLp.toLp 2 (fun _ => r * (1 - ‖(x : E)‖)),
          mul_nonneg hr.le (sub_nonneg.mpr (norm_ball_le x))⟩ : EuclideanHalfSpace 1)) := by
      fun_prop
    exact hc.continuousOn

/-- The genuine collar has the punctured closed ball as its open target. -/
def chart (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) :
    OpenPartialHomeomorph (Sphere E × EuclideanHalfSpace 1) (Ball E) where
  toFun := forward r hr
  invFun := backward n₀ r hr
  source := {p | depth p < r}
  target := {x | (x : E) ≠ 0}
  map_source' := fun _ hp => forward_mem_target r hr hp
  map_target' := fun _ hx => backward_mem_source n₀ r hr hx
  left_inv' := fun _ hp => backward_forward n₀ r hr hp
  right_inv' := fun _ hx => forward_backward n₀ r hr hx
  open_source := isOpen_lt continuous_depth continuous_const
  open_target := isClosed_eq continuous_subtype_val continuous_const |>.isOpen_compl
  continuousOn_toFun := (continuous_forward r hr).continuousOn
  continuousOn_invFun := continuousOn_backward n₀ r hr

@[simp] theorem chart_source (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) :
    (chart n₀ r hr).source = {p | depth p < r} := rfl

@[simp] theorem chart_target (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) :
    (chart n₀ r hr).target = {x : Ball E | (x : E) ≠ 0} := rfl

theorem chart_formula (n₀ : Sphere E) (r : ℝ) (hr : 0 < r)
    {p : Sphere E × EuclideanHalfSpace 1} (hp : p ∈ (chart n₀ r hr).source) :
    ((chart n₀ r hr p : Ball E) : E) = (1 - depth p / r) • (p.1 : E) := by
  change radialScale r p • (p.1 : E) = _
  rw [radialScale_of_lt hr hp]

theorem chart_boundary (n₀ : Sphere E) (r : ℝ) (hr : 0 < r) (n : Sphere E) :
    ((chart n₀ r hr (n, 0) : Ball E) : E) = (n : E) := by
  rw [chart_formula n₀ r hr (show depth (n, 0) < r from hr)]
  change (1 - (0 : ℝ) / r) • (n : E) = (n : E)
  simp only [zero_div, sub_zero, one_smul]

end ExtendibilityPaper.Geometry.RoundBall.RadialCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.chart,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.backward_forward,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.forward_backward,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.chart_formula,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.chart_boundary] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
