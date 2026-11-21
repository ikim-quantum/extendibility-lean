import ExtendibilityPaper.Geometry.SmoothStarRadialBoundary
import ExtendibilityPaper.Geometry.SmoothRadialDiffeomorph

/-! # A smooth ambient disk parametrization from radial transversality

The actual zero level and its unique positive radial crossings determine a
global diffeomorphism taking the unit ball exactly onto the sublevel. Near
zero the map is a positive scalar multiplication. This linear core permits
a subsequent compactly supported contraction to an exactly round ball.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothStarRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
  (hcompact : IsCompact {x | f x≤0}) (hzero : f 0<0)
  (hrad : ∀ x, f x=0 → 0<fderiv ℝ f x x)

def coreRadius : ℝ :=
  (SmoothStarRadialBoundary.exists_uniform_radius_lower hf hcompact hzero hrad).choose

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coreRadius_pos : 0<coreRadius hf hcompact hzero hrad :=
  (SmoothStarRadialBoundary.exists_uniform_radius_lower hf hcompact hzero hrad).choose_spec.1

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coreRadius_le {x : E} (hx : ‖x‖=1) :
    coreRadius hf hcompact hzero hrad≤SmoothStarRadialBoundary.radius hf hcompact hzero hrad x :=
  (SmoothStarRadialBoundary.exists_uniform_radius_lower hf hcompact hzero hrad).choose_spec.2 x hx

def amplitude (x : E) : ℝ :=
  ‖x‖*SmoothStarRadialBoundary.radius hf hcompact hzero hrad x-coreRadius hf hcompact hzero hrad

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem amplitude_homogeneous (t : ℝ) (ht : 0<t) (x : E) :
    amplitude hf hcompact hzero hrad (t • x)=amplitude hf hcompact hzero hrad x := by
  unfold amplitude
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    SmoothStarRadialBoundary.radius_smul hf hcompact hzero hrad ht]
  field_simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem amplitude_nonneg (x : E) (hx : x≠0) : 0≤amplitude hf hcompact hzero hrad x := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖=1 := by simp [norm_smul,hn.ne']
  have hh := coreRadius_le hf hcompact hzero hrad hunit
  rw [SmoothStarRadialBoundary.radius_smul hf hcompact hzero hrad (inv_pos.mpr hn),inv_inv] at hh
  exact sub_nonneg.mpr hh

omit [FiniteDimensional ℝ E] in
theorem amplitude_contDiffAt (x : E) (hx : x≠0) :
    ContDiffAt ℝ ∞ (amplitude hf hcompact hzero hrad) x :=
  ((contDiffAt_norm ℝ hx).mul
    (SmoothStarRadialBoundary.contDiffAt_radius hf hcompact hzero hrad hx)).sub contDiffAt_const

def diffeomorph : E ≃ₘ[ℝ] E :=
  SmoothRadial.diffeomorph (coreRadius_pos hf hcompact hzero hrad)
    (amplitude_nonneg hf hcompact hzero hrad) (amplitude_homogeneous hf hcompact hzero hrad)
    (amplitude_contDiffAt hf hcompact hzero hrad)

local notation "c₀" => coreRadius hf hcompact hzero hrad
local notation "A₀" => amplitude hf hcompact hzero hrad
local notation "α" => SmoothRadial.coefficient c₀ A₀
local notation "D" => diffeomorph hf hcompact hzero hrad

@[simp] theorem diffeomorph_apply (x : E) : D x=α x • x := rfl

@[simp] theorem diffeomorph_zero : D (0:E)=0 := by simp

theorem diffeomorph_linear_core {x : E} (hx : ‖x‖≤1/2) : D x=c₀ • x := by
  rw [diffeomorph_apply,SmoothRadial.coefficient_small c₀ A₀ hx]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coefficient_le_radial_boundary {x : E} (hx : x≠0) :
    α x≤‖x‖*SmoothStarRadialBoundary.radius hf hcompact hzero hrad x := by
  have hh := mul_le_mul_of_nonneg_right
    (Real.smoothTransition.le_one (4*‖x‖^2-1)) (amplitude_nonneg hf hcompact hzero hrad x hx)
  change c₀+Real.smoothTransition (4*‖x‖^2-1)*A₀ x≤_
  dsimp [amplitude] at *
  linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coefficient_eq_radial_boundary {x : E} (hx : 1≤‖x‖) :
    α x=‖x‖*SmoothStarRadialBoundary.radius hf hcompact hzero hrad x := by
  rw [SmoothRadial.coefficient_large _ _ hx]
  simp [amplitude]

/-- Exact membership in the constructed actual sublevel. -/
theorem mem_sublevel_iff (x : E) : f (D x)≤0 ↔ ‖x‖≤1 := by
  by_cases hx : x=0
  · subst x; simp [hzero.le]
  have hα := SmoothRadial.coefficient_pos (coreRadius_pos hf hcompact hzero hrad)
    (amplitude_nonneg hf hcompact hzero hrad) x
  have hr := SmoothStarRadialBoundary.radius_pos hf hcompact hzero hrad hx
  rw [diffeomorph_apply,
    SmoothStarRadialBoundary.ray_mem_sublevel_iff hf hcompact hzero hrad hx hα.le]
  constructor
  · intro hh
    by_contra hn
    have hn' : 1<‖x‖ := lt_of_not_ge hn
    rw [coefficient_eq_radial_boundary hf hcompact hzero hrad hn'.le] at hh
    nlinarith
  · intro hn
    exact (coefficient_le_radial_boundary hf hcompact hzero hrad hx).trans (by nlinarith)

theorem mem_level_iff (x : E) : f (D x)=0 ↔ ‖x‖=1 := by
  by_cases hx : x=0
  · subst x; simp [ne_of_lt hzero]
  have hα := SmoothRadial.coefficient_pos (coreRadius_pos hf hcompact hzero hrad)
    (amplitude_nonneg hf hcompact hzero hrad) x
  have hr := SmoothStarRadialBoundary.radius_pos hf hcompact hzero hrad hx
  constructor
  · intro hz
    have he : α x=SmoothStarRadialBoundary.radius hf hcompact hzero hrad x :=
      SmoothStarRadialBoundary.radius_unique hf hcompact hzero hrad hx hα hz
    have hle := (mem_sublevel_iff hf hcompact hzero hrad x).mp hz.le
    have hh := coefficient_le_radial_boundary hf hcompact hzero hrad hx
    rw [he] at hh
    nlinarith
  · intro hn
    rw [diffeomorph_apply,coefficient_eq_radial_boundary hf hcompact hzero hrad hn.ge,hn,one_mul]
    exact SmoothStarRadialBoundary.radius_mem_level hf hcompact hzero hrad hx

theorem image_closedBall : D '' closedBall (0:E) 1={x | f x≤0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_sublevel_iff hf hcompact hzero hrad x).mpr (by simpa using hx)
  · intro hy
    refine ⟨(D).symm y,?_,(D).apply_symm_apply y⟩
    simpa using (mem_sublevel_iff hf hcompact hzero hrad ((D).symm y)).mp
      (by simpa only [Diffeomorph.apply_symm_apply,mem_ofPred_eq] using hy)

theorem image_sphere : D '' sphere (0:E) 1={x | f x=0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_level_iff hf hcompact hzero hrad x).mpr (by simpa using hx)
  · intro hy
    refine ⟨(D).symm y,?_,(D).apply_symm_apply y⟩
    simpa using (mem_level_iff hf hcompact hzero hrad ((D).symm y)).mp
      (by simpa only [Diffeomorph.apply_symm_apply,mem_ofPred_eq] using hy)

theorem mem_strict_sublevel_iff (x : E) : f (D x)<0 ↔ ‖x‖<1 := by
  constructor
  · intro hx
    have hle := (mem_sublevel_iff hf hcompact hzero hrad x).mp hx.le
    apply lt_of_le_of_ne hle
    intro he
    have hz := (mem_level_iff hf hcompact hzero hrad x).mpr he
    linarith
  · intro hx
    have hle := (mem_sublevel_iff hf hcompact hzero hrad x).mpr hx.le
    apply lt_of_le_of_ne hle
    intro he
    have hz := (mem_level_iff hf hcompact hzero hrad x).mp he
    linarith

theorem image_ball : D '' ball (0:E) 1={x | f x<0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_strict_sublevel_iff hf hcompact hzero hrad x).mpr (by simpa using hx)
  · intro hy
    refine ⟨(D).symm y,?_,(D).apply_symm_apply y⟩
    simpa using (mem_strict_sublevel_iff hf hcompact hzero hrad ((D).symm y)).mp
      (by simpa only [Diffeomorph.apply_symm_apply,mem_ofPred_eq] using hy)

/-- The fixed support of radial shrinking lies in the doubled actual body. -/
theorem image_closedBall_two_subset_double :
    D '' closedBall (0:E) 2 ⊆ (fun x : E => (2:ℝ) • x) '' {x | f x≤0} := by
  rintro y ⟨x,hx,rfl⟩
  refine ⟨(1/2:ℝ) • D x,?_,?_⟩
  · by_cases hx0 : x=0
    · subst x
      simpa only [diffeomorph_zero,smul_zero,mem_ofPred_eq] using hzero.le
    have hα := SmoothRadial.coefficient_pos (coreRadius_pos hf hcompact hzero hrad)
      (amplitude_nonneg hf hcompact hzero hrad) x
    have hr := SmoothStarRadialBoundary.radius_pos hf hcompact hzero hrad hx0
    have hn : ‖x‖≤2 := by simpa using hx
    have hbound := coefficient_le_radial_boundary hf hcompact hzero hrad hx0
    change f ((1/2:ℝ) • (α x • x))≤0
    rw [smul_smul]
    exact (SmoothStarRadialBoundary.ray_mem_sublevel_iff hf hcompact hzero hrad hx0
      (by positivity : 0≤(1/2:ℝ)*α x)).mpr (by nlinarith)
  · change (2:ℝ) • ((1/2:ℝ) • D x)=D x
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

end ExtendibilityPaper.Geometry.SmoothStarRadial
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.coreRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.coreRadius_le,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.amplitude_homogeneous,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.amplitude_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.amplitude_contDiffAt,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.diffeomorph_zero,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.diffeomorph_linear_core,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.coefficient_le_radial_boundary,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.coefficient_eq_radial_boundary,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.mem_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.mem_level_iff,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.image_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.image_sphere,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.mem_strict_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.image_ball,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.image_closedBall_two_subset_double] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
