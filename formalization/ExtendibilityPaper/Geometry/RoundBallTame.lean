import ExtendibilityPaper.Geometry.RoundBallManifold
import ExtendibilityPaper.Geometry.RoundBallTameSphere
import ExtendibilityPaper.Geometry.TameParameterSpace

/-!
# The actual round ball is tame at its radius

The source is the closed unit ball with its proved half-space atlas. The
physical map is `x ↦ center + radius • x`, the boundary is the standard unit
sphere, and its normal is the sphere vector itself. The inward collar is the
explicit radial open partial homeomorphism, with a smooth inverse on the
punctured closed ball.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundBall

variable (d : ℕ) [NeZero d]

def boundaryInclusion (n : Boundary d) : Source d :=
  ⟨n.val, Metric.sphere_subset_closedBall n.property⟩

theorem contMDiff_boundaryInclusion :
    ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ (boundaryInclusion d) :=
  (contMDiff_iff_coe d).mpr (contMDiff_boundary_coe d)

theorem boundaryInclusion_embedding : Topology.IsEmbedding (boundaryInclusion d) :=
  Topology.IsEmbedding.of_comp (contMDiff_boundaryInclusion d).continuous
    continuous_subtype_val Topology.IsEmbedding.subtypeVal

theorem boundaryInclusion_range : range (boundaryInclusion d) = (𝓡∂ d).boundary (Source d) := by
  rw [boundary_eq_sphere]
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact mem_sphere_zero_iff_norm.mp n.property
  · intro hx
    exact ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩, Subtype.ext rfl⟩

theorem boundaryInclusion_derivative_injective (n : Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) (boundaryInclusion d) n) := by
  have hcomp := mfderiv_comp n
    ((contMDiff_coe d).mdifferentiableAt (x := boundaryInclusion d n) (by simp))
    ((contMDiff_boundaryInclusion d).mdifferentiableAt (x := n) (by simp))
  have h := boundary_coe_derivative_injective d n
  change mfderiv (𝓡 (d-1)) (𝓡 d) (fun n : Boundary d => (n : Ambient d)) n = _ at hcomp
  rw [hcomp] at h
  exact fun _ _ hh => h (congrArg (mfderiv (𝓡∂ d) (𝓡 d)
    (fun x : Source d => x.val) (boundaryInclusion d n)) hh)

def boundary : SmoothBoundary d (Source d) (Boundary d) where
  inclusion := ⟨boundaryInclusion d, contMDiff_boundaryInclusion d⟩
  embedding := boundaryInclusion_embedding d
  range_eq := boundaryInclusion_range d
  differential_injective := boundaryInclusion_derivative_injective d

def physicalMap (center : Ambient d) (r : ℝ) : C^∞⟮𝓡∂ d, Source d; 𝓡 d, Ambient d⟯ := by
  refine ⟨fun x => center + r • x.val, contMDiff_const.add ?_⟩
  exact (contMDiff_const : ContMDiff (𝓡∂ d) 𝓘(ℝ, ℝ) ∞ (fun _ : Source d => r)).smul
    (contMDiff_coe d)

theorem physicalMap_derivative (center : Ambient d) (r : ℝ) (x : Source d) :
    mfderiv (𝓡∂ d) (𝓡 d) (physicalMap d center r) x =
      r • mfderiv (𝓡∂ d) (𝓡 d) (fun x : Source d => x.val) x :=
  mfderiv_affine d ((contMDiff_coe d).mdifferentiableAt (by simp)) center r

def immersion (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    ImmersedRegion d (Source d) (Boundary d) where
  boundary := boundary d
  map := physicalMap d center r
  differential_injective x := by
    rw [physicalMap_derivative]
    intro v w h
    apply mfderiv_coe_injective d x
    exact smul_right_injective (Ambient d) hr.ne' h

@[simp] theorem immersion_boundaryMap (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (n : Boundary d) : (immersion d center r hr).boundaryMap n = center + r • (n : Ambient d) := rfl

theorem immersion_boundaryDerivative (center : Ambient d) (r : ℝ) (hr : 0 < r)
    (n : Boundary d) :
    (immersion d center r hr).boundaryDerivative n =
      r • mvfderiv (𝓡 (d-1)) (fun n : Boundary d => (n : Ambient d)) n :=
  mfderiv_affine d ((contMDiff_boundary_coe d).mdifferentiableAt (by simp)) center r

def normal (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    (immersion d center r hr).UnitNormal where
  map := ⟨fun n => (n : Ambient d), contMDiff_boundary_coe d⟩
  norm_one := fun n => mem_sphere_zero_iff_norm.mp n.property
  orthogonal n v := by
    rw [immersion_boundaryDerivative]
    change inner ℝ (r • (mvfderiv (𝓡 (d-1))
      (fun n : Boundary d => (n : Ambient d)) n v)) (n : Ambient d) = 0
    have ho : inner ℝ ((mvfderiv (𝓡 (d-1))
        (fun n : Boundary d => (n : Ambient d)) n) v) (n : Ambient d) = 0 :=
      boundary_coe_derivative_orthogonal d n v
    rw [real_inner_smul_left, ho, mul_zero]

theorem curvature (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    (immersion d center r hr).CurvatureBound (normal d center r hr) r := by
  intro n v
  rw [immersion_boundaryDerivative]
  change r * ‖mvfderiv (𝓡 (d-1)) (fun n : Boundary d => (n : Ambient d)) n v‖ ≤
    ‖r • mvfderiv (𝓡 (d-1)) (fun n : Boundary d => (n : Ambient d)) n v‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]

namespace RadialCollar

theorem contMDiffOn_chart (n₀ : Boundary d) (r : ℝ) (hr : 0 < r) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (chart n₀ r hr) (chart n₀ r hr).source :=
  (contMDiffOn_iff_coe d).mpr (contMDiffOn_chart_val d n₀ r hr)

theorem contMDiffOn_norm_coe :
    ContMDiffOn (𝓡∂ d) 𝓘(ℝ, ℝ) ∞ (fun x : Source d => ‖x.val‖)
      {x : Source d | x.val ≠ 0} := by
  intro x hx
  exact (contDiffAt_norm ℝ hx).comp_contMDiffWithinAt
    ((contMDiff_coe d x).contMDiffWithinAt)

theorem contMDiffOn_backward (n₀ : Boundary d) (r : ℝ) (hr : 0 < r) :
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (backward n₀ r hr) {x : Source d | x.val ≠ 0} := by
  have hn := contMDiffOn_norm_coe d
  have hd : ContMDiffOn (𝓡∂ d) (𝓡 d) ∞
      (fun x : Source d => (direction n₀ x.val : Ambient d)) {x : Source d | x.val ≠ 0} := by
    have hh := (hn.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul (contMDiff_coe d).contMDiffOn
    exact hh.congr (fun x hx => direction_of_ne n₀ hx)
  have hdir : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞
      (fun x : Source d => direction n₀ x.val) {x : Source d | x.val ≠ 0} :=
    contMDiffOn_into_sphere d (isClosed_eq continuous_subtype_val continuous_const |>.isOpen_compl) hd
  have hscalar : ContMDiffOn (𝓡∂ d) 𝓘(ℝ, ℝ) ∞
      (fun x : Source d => r * (1 - ‖x.val‖)) {x : Source d | x.val ≠ 0} :=
    contMDiffOn_const.mul (contMDiffOn_const.sub hn)
  have hpi : ContMDiffOn (𝓡∂ d) 𝓘(ℝ, Fin 1 → ℝ) ∞
      (fun x : Source d => fun _ : Fin 1 => r * (1 - ‖x.val‖))
      {x : Source d | x.val ≠ 0} := contMDiffOn_pi_space.mpr (fun _ => hscalar)
  have hvec : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun x : Source d => WithLp.toLp 2 (fun _ : Fin 1 => r * (1 - ‖x.val‖)))
      {x : Source d | x.val ≠ 0} :=
    PiLp.contDiff_toLp.contMDiff.comp_contMDiffOn hpi
  have hhalf : ContMDiffOn (𝓡∂ d) (𝓡∂ 1) ∞
      (fun x : Source d => (backward n₀ r hr x).2) {x : Source d | x.val ≠ 0} :=
    contMDiffOn_into_model (𝓡∂ 1) hvec
  exact hdir.prodMk hhalf

theorem contMDiffOn_chart_symm (n₀ : Boundary d) (r : ℝ) (hr : 0 < r) :
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (chart n₀ r hr).symm (chart n₀ r hr).target :=
  contMDiffOn_backward d n₀ r hr

end RadialCollar

/-- The radial collar reaches every point of the closed ball except its center. -/
def collar (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    (immersion d center r hr).InnerNormalCollar (normal d center r hr) r where
  chart := RadialCollar.chart (boundaryBasepoint d) r hr
  source_eq := rfl
  smooth := RadialCollar.contMDiffOn_chart d (boundaryBasepoint d) r hr
  smooth_symm := RadialCollar.contMDiffOn_chart_symm d (boundaryBasepoint d) r hr
  boundary_eq n := Subtype.ext (RadialCollar.chart_boundary (boundaryBasepoint d) r hr n)
  normal_formula p hp := by
    change center + r • (((RadialCollar.chart (boundaryBasepoint d) r hr) p : Source d) : Ambient d) =
      center + r • (p.1 : Ambient d) - RadialCollar.depth p • (p.1 : Ambient d)
    rw [RadialCollar.chart_formula _ _ _ hp, smul_smul]
    have hs : r * (1 - RadialCollar.depth p / r) = r - RadialCollar.depth p := by
      field_simp
    rw [hs, sub_smul]
    abel

theorem isTame (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    (immersion d center r hr).IsTame r :=
  ⟨hr, normal d center r hr, curvature d center r hr, ⟨collar d center r hr⟩⟩

/-- A round ball supplies an actual point of the tame-immersion parameter space. -/
def point (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    TameParameterSpace.Point (boundary d) r where
  f := immersion d center r hr
  boundary_eq := rfl
  normal := normal d center r hr
  positive := hr
  curvature := curvature d center r hr
  collar_exists := ⟨collar d center r hr⟩

theorem physicalMap_injective (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    Function.Injective (physicalMap d center r) := by
  intro x y h
  apply Subtype.ext
  exact smul_right_injective (Ambient d) hr.ne' (add_left_cancel h)

/-- The parametrized physical region is exactly the requested round ball. -/
theorem physicalMap_range (center : Ambient d) (r : ℝ) (hr : 0 < r) :
    range (physicalMap d center r) = Metric.closedBall center r := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖center + r • x.val - center‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [RadialCollar.norm_ball_le x]
  · intro hy
    have hnorm : ‖y - center‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hx : r⁻¹ • (y - center) ∈ Metric.closedBall (0 : Ambient d) 1 := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖r⁻¹ • (y - center)‖ = ‖y - center‖ / r := by
          simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
            div_eq_mul_inv, mul_comm]
        _ ≤ 1 := (div_le_one hr).mpr hnorm
    refine ⟨⟨r⁻¹ • (y - center), hx⟩, ?_⟩
    change center + r • (r⁻¹ • (y - center)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundBall.boundary,
      ``ExtendibilityPaper.Geometry.RoundBall.immersion,
      ``ExtendibilityPaper.Geometry.RoundBall.normal,
      ``ExtendibilityPaper.Geometry.RoundBall.curvature,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.contMDiffOn_chart_symm,
      ``ExtendibilityPaper.Geometry.RoundBall.collar,
      ``ExtendibilityPaper.Geometry.RoundBall.isTame,
      ``ExtendibilityPaper.Geometry.RoundBall.point,
      ``ExtendibilityPaper.Geometry.RoundBall.physicalMap_injective,
      ``ExtendibilityPaper.Geometry.RoundBall.physicalMap_range] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
