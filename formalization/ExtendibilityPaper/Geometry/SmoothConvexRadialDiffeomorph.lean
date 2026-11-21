import ExtendibilityPaper.Geometry.SmoothRadialDiffeomorph
import ExtendibilityPaper.Geometry.ConvexRadialBoundary

/-! # A genuine smooth disk parametrization of a convex smooth sublevel

The sole geometric assumptions are smooth convexity, compactness of the
sublevel and strict interiority of zero. The radius is the actual gauge
radius; its uniform positive lower bound and all radial-map hypotheses are
derived. The resulting ambient diffeomorphism preserves every oriented ray.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothConvexRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : ConvexOn ℝ univ f)
    (hcompact : IsCompact {x | f x≤0}) (hzero : f 0<0)

def coreRadius : ℝ := (ConvexRadialBoundary.exists_uniform_radius_lower hf hcompact hzero).choose

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coreRadius_pos : 0<coreRadius hf hcompact hzero :=
  (ConvexRadialBoundary.exists_uniform_radius_lower hf hcompact hzero).choose_spec.1

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coreRadius_le {x : E} (hx : ‖x‖=1) :
    coreRadius hf hcompact hzero≤ConvexRadialBoundary.radius f x :=
  (ConvexRadialBoundary.exists_uniform_radius_lower hf hcompact hzero).choose_spec.2 x hx

def amplitude (x : E) : ℝ := ‖x‖*ConvexRadialBoundary.radius f x-coreRadius hf hcompact hzero

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem amplitude_homogeneous (t : ℝ) (ht : 0<t) (x : E) :
    amplitude hf hcompact hzero (t • x)=amplitude hf hcompact hzero x := by
  unfold amplitude
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,ConvexRadialBoundary.radius_smul ht]
  field_simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem amplitude_nonneg (x : E) (hx : x≠0) : 0≤amplitude hf hcompact hzero x := by
  have hnorm : 0<‖x‖ := norm_pos_iff.mpr hx
  have hn : ‖‖x‖⁻¹ • x‖=1 := by simp [norm_smul,hnorm.ne']
  have hh := coreRadius_le hf hcompact hzero hn
  rw [ConvexRadialBoundary.radius_smul (inv_pos.mpr hnorm),inv_inv] at hh
  exact sub_nonneg.mpr hh

include hc in
omit [FiniteDimensional ℝ E] in
theorem amplitude_contDiffAt (x : E) (hx : x≠0) :
    ContDiffAt ℝ ∞ (amplitude hf hcompact hzero) x :=
  ((contDiffAt_norm ℝ hx).mul
    (ConvexRadialBoundary.contDiffAt_radius_of_convex hf hcompact hzero hc hx)).sub contDiffAt_const

/-- The ambient smooth map and its smooth inverse are fully constructed. -/
def diffeomorph : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ :=
  SmoothRadial.diffeomorph (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) (amplitude_homogeneous hf hcompact hzero)
    (amplitude_contDiffAt hf hc hcompact hzero)

@[simp] theorem diffeomorph_apply (x : E) :
    diffeomorph hf hc hcompact hzero x =
      SmoothRadial.coefficient (coreRadius hf hcompact hzero) (amplitude hf hcompact hzero) x • x := rfl

@[simp] theorem diffeomorph_zero : diffeomorph hf hc hcompact hzero 0=0 := by
  simp

local notation "c₀" => coreRadius hf hcompact hzero
local notation "A₀" => amplitude hf hcompact hzero
local notation "α" => SmoothRadial.coefficient c₀ A₀
local notation "D" => diffeomorph hf hc hcompact hzero

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coefficient_le_radial_boundary {x : E} (hx : x≠0) :
    α x≤‖x‖*ConvexRadialBoundary.radius f x := by
  have hh := mul_le_mul_of_nonneg_right
    (Real.smoothTransition.le_one (4*‖x‖^2-1)) (amplitude_nonneg hf hcompact hzero x hx)
  change c₀+Real.smoothTransition (4*‖x‖^2-1)*A₀ x≤_
  dsimp [amplitude] at *
  linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coefficient_eq_radial_boundary {x : E} (hx : 1≤‖x‖) :
    α x=‖x‖*ConvexRadialBoundary.radius f x := by
  rw [SmoothRadial.coefficient_large _ _ hx]
  simp [amplitude]

/-- Exact membership in the actual convex body, not only a topological
comparison with an independently chosen disk. -/
theorem mem_sublevel_iff (x : E) : f (D x)≤0 ↔ ‖x‖≤1 := by
  by_cases hx : x=0
  · subst x
    simp [hzero.le]
  have hα := SmoothRadial.coefficient_pos (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) x
  have hr := ConvexRadialBoundary.radius_pos hf hcompact hzero hx
  rw [diffeomorph_apply,ConvexRadialBoundary.ray_mem_sublevel_iff hf
    (by simpa using hc.convex_le 0) hcompact hzero hx hα.le]
  constructor
  · intro hh
    by_contra hn
    have hn' : 1<‖x‖ := lt_of_not_ge hn
    rw [coefficient_eq_radial_boundary hf hcompact hzero hn'.le] at hh
    nlinarith
  · intro hn
    exact (coefficient_le_radial_boundary hf hcompact hzero hx).trans
      (by nlinarith)

/-- Exact boundary membership follows from the unique actual positive
radial zero of the convex function. -/
theorem mem_level_iff (x : E) : f (D x)=0 ↔ ‖x‖=1 := by
  by_cases hx : x=0
  · subst x
    simp [ne_of_lt hzero]
  have hα := SmoothRadial.coefficient_pos (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) x
  have hr := ConvexRadialBoundary.radius_pos hf hcompact hzero hx
  have hK : Convex ℝ {x | f x≤0} := by simpa using hc.convex_le 0
  constructor
  · intro hz
    have he : α x=ConvexRadialBoundary.radius f x :=
      ConvexRadialBoundary.radius_unique hf hK hzero
        (fun y hy => convex_zeroLevel_radial_pos hc hzero hy (hf.differentiable (by simp) y)) hα hz
    have hle := (mem_sublevel_iff hf hc hcompact hzero x).mp hz.le
    have hh := coefficient_le_radial_boundary hf hcompact hzero hx
    rw [he] at hh
    nlinarith
  · intro hn
    rw [diffeomorph_apply,coefficient_eq_radial_boundary hf hcompact hzero hn.ge,hn,one_mul]
    exact ConvexRadialBoundary.radius_mem_level hf hK hcompact hzero hx

theorem image_closedBall : D '' closedBall (0:E) 1={x | f x≤0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_sublevel_iff hf hc hcompact hzero x).mpr (by simpa using hx)
  · intro hy
    refine ⟨(D).symm y,?_,(D).apply_symm_apply y⟩
    simpa using (mem_sublevel_iff hf hc hcompact hzero ((D).symm y)).mp
      (by simpa only [Diffeomorph.apply_symm_apply,mem_ofPred_eq] using hy)

theorem image_sphere : D '' sphere (0:E) 1={x | f x=0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_level_iff hf hc hcompact hzero x).mpr (by simpa using hx)
  · intro hy
    refine ⟨(D).symm y,?_,(D).apply_symm_apply y⟩
    simpa using (mem_level_iff hf hc hcompact hzero ((D).symm y)).mp
      (by simpa only [Diffeomorph.apply_symm_apply,mem_ofPred_eq] using hy)

theorem ray_preserved (x : E) : ∃t:ℝ, 0<t ∧ D x=t • x :=
  SmoothRadial.diffeomorph_ray (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) (amplitude_homogeneous hf hcompact hzero)
    (amplitude_contDiffAt hf hc hcompact hzero) x

theorem linear_nonneg_iff (ℓ : E →ₗ[ℝ] ℝ) (x : E) : 0≤ℓ (D x) ↔ 0≤ℓ x :=
  SmoothRadial.diffeomorph_linear_nonneg_iff (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) (amplitude_homogeneous hf hcompact hzero)
    (amplitude_contDiffAt hf hc hcompact hzero) ℓ x

theorem linear_zero_iff (ℓ : E →ₗ[ℝ] ℝ) (x : E) : ℓ (D x)=0 ↔ ℓ x=0 :=
  SmoothRadial.diffeomorph_linear_zero_iff (coreRadius_pos hf hcompact hzero)
    (amplitude_nonneg hf hcompact hzero) (amplitude_homogeneous hf hcompact hzero)
    (amplitude_contDiffAt hf hc hcompact hzero) ℓ x


/-- On the unit sphere the map is exactly the gauge boundary point. -/
theorem sphere_apply {x : E} (hx : ‖x‖=1) :
    D x=ConvexRadialBoundary.radius f x • x := by
  rw [diffeomorph_apply,coefficient_eq_radial_boundary hf hcompact hzero hx.ge,hx,one_mul]

/-- The same map respects the marked halfspaces on every chosen subset. -/
theorem image_inter_linear_nonneg (s : Set E) (ℓ : E →ₗ[ℝ] ℝ) :
    D '' (s ∩ {x | 0≤ℓ x})=(D '' s) ∩ {x | 0≤ℓ x} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hℓ⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(linear_nonneg_iff hf hc hcompact hzero ℓ x).mpr hℓ⟩
  · rintro ⟨⟨x,hx,rfl⟩,hℓ⟩
    exact ⟨x,⟨hx,(linear_nonneg_iff hf hc hcompact hzero ℓ x).mp hℓ⟩,rfl⟩

theorem image_inter_linear_zero (s : Set E) (ℓ : E →ₗ[ℝ] ℝ) :
    D '' (s ∩ {x | ℓ x=0})=(D '' s) ∩ {x | ℓ x=0} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hℓ⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(linear_zero_iff hf hc hcompact hzero ℓ x).mpr hℓ⟩
  · rintro ⟨⟨x,hx,rfl⟩,hℓ⟩
    exact ⟨x,⟨hx,(linear_zero_iff hf hc hcompact hzero ℓ x).mp hℓ⟩,rfl⟩

end ExtendibilityPaper.Geometry.SmoothConvexRadial

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothConvexRadial.coreRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.amplitude_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.amplitude_homogeneous,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.amplitude_contDiffAt,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.mem_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.mem_level_iff,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.image_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.image_sphere,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.ray_preserved,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.linear_nonneg_iff,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.linear_zero_iff,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.sphere_apply,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.image_inter_linear_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothConvexRadial.image_inter_linear_zero] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
