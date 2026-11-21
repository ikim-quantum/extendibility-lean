import ExtendibilityPaper.SectionNine.ReverseEquatorialCutCorrection
import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint
import ExtendibilityPaper.Geometry.NearestPointRay
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth nearest projection onto a compact regular level with reach

For a compact regular zero level of a smooth function the normal coordinate
map sends a level point and a height to the point at that signed height on
the normal line, together with the value of the function. Its differential
on the level is invertible, so it is locally injective there. Uniqueness of
nearest points then shows that every normal segment shorter than the reach
realizes the distance. On the whole open tube of the reach radius the
differential stays invertible, because the nearest projection is Lipschitz
on smaller tubes. Hence the nearest projection is smooth on the tube. No
curvature bound or tube radius is assumed. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ}

/-- Normal coordinates of a regular level, together with the level value. -/
def normalCoord (f : E → ℝ) (x : E × ℝ) : E × ℝ := (x.1 + x.2 • normal f x.1, f x.1)

/-- The differential of the normal coordinate map. -/
def normalCoordDeriv (f : E → ℝ) (p : E) (s : ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.fst ℝ E ℝ) +
    (s • (fderiv ℝ (normal f) p).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (normal f p))).prod
    ((fderiv ℝ f p).comp (ContinuousLinearMap.fst ℝ E ℝ))

theorem normalCoordDeriv_apply (f : E → ℝ) (p : E) (s : ℝ) (v : E) (τ : ℝ) :
    normalCoordDeriv f p s (v, τ) =
      (v + (s • fderiv ℝ (normal f) p v + τ • normal f p), fderiv ℝ f p v) := rfl

theorem isOpen_regular (hf : ContDiff ℝ ∞ f) : IsOpen {x | 0 < ‖fderiv ℝ f x‖} :=
  isOpen_lt continuous_const (hf.continuous_fderiv (by simp)).norm

theorem contDiffAt_normal (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖) :
    ContDiffAt ℝ ∞ (normal f) p :=
  (contDiffOn_normal hf (U := {x | 0 < ‖fderiv ℝ f x‖}) (fun _ hx => hx)).contDiffAt
    ((isOpen_regular hf).mem_nhds hp)

theorem hasFDerivAt_normal (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖) :
    HasFDerivAt (normal f) (fderiv ℝ (normal f) p) p :=
  ((contDiffAt_normal hf hp).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_normalCoord (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖)
    (s : ℝ) : HasFDerivAt (normalCoord f) (normalCoordDeriv f p s) (p, s) := by
  have hN := hasFDerivAt_normal hf hp
  have h1 : HasFDerivAt (fun x : E × ℝ => x.1) (ContinuousLinearMap.fst ℝ E ℝ) (p, s) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E × ℝ => x.2) (ContinuousLinearMap.snd ℝ E ℝ) (p, s) :=
    hasFDerivAt_snd
  have hNc : HasFDerivAt (fun x : E × ℝ => normal f x.1)
      ((fderiv ℝ (normal f) p).comp (ContinuousLinearMap.fst ℝ E ℝ)) (p, s) :=
    (show HasFDerivAt (normal f) (fderiv ℝ (normal f) p) ((p, s) : E × ℝ).1 from hN).comp (p, s) h1
  have hfc : HasFDerivAt (fun x : E × ℝ => f x.1)
      ((fderiv ℝ f p).comp (ContinuousLinearMap.fst ℝ E ℝ)) (p, s) :=
    (show HasFDerivAt f (fderiv ℝ f p) ((p, s) : E × ℝ).1 from
      (hf.differentiable (by simp) p).hasFDerivAt).comp (p, s) h1
  exact (h1.add (h2.smul hNc)).prodMk hfc

theorem contDiffAt_normalCoord (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖)
    (s : ℝ) : ContDiffAt ℝ ∞ (normalCoord f) (p, s) := by
  have hN : ContDiffAt ℝ ∞ (fun x : E × ℝ => normal f x.1) (p, s) :=
    (show ContDiffAt ℝ ∞ (normal f) ((p, s) : E × ℝ).1 from contDiffAt_normal hf hp).comp (p, s)
      contDiffAt_fst
  have hfc : ContDiffAt ℝ ∞ (fun x : E × ℝ => f x.1) (p, s) :=
    (show ContDiffAt ℝ ∞ f ((p, s) : E × ℝ).1 from hf.contDiffAt).comp (p, s) contDiffAt_fst
  exact (contDiffAt_fst.add (contDiffAt_snd.smul hN)).prodMk hfc

/-- The derivative of the unit normal is tangent to the unit sphere. -/
theorem inner_normal_fderiv (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖) (v : E) :
    ⟪normal f p, fderiv ℝ (normal f) p v⟫_ℝ = 0 := by
  have hN := hasFDerivAt_normal hf hp
  have h := hN.inner ℝ hN
  have hconst : (fun t => ⟪normal f t, normal f t⟫_ℝ) =ᶠ[𝓝 p] fun _ => (1:ℝ) := by
    filter_upwards [(isOpen_regular hf).mem_nhds hp] with x hx
    rw [real_inner_self_eq_norm_sq, norm_normal f hx, one_pow]
  have h0 : HasFDerivAt (fun t => ⟪normal f t, normal f t⟫_ℝ) (0 : E →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (1:ℝ) p).congr_of_eventuallyEq hconst
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) (h.unique h0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at he
  have hc := real_inner_comm (normal f p) (fderiv ℝ (normal f) p v)
  linarith

theorem inner_normal_self (f : E → ℝ) {p : E} (hp : 0 < ‖fderiv ℝ f p‖) :
    ⟪normal f p, normal f p⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_normal f hp, one_pow]

/-- A kernel vector of the differential has no height component and its
base component is tangent. -/
theorem normalCoordDeriv_kernel (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖)
    {s : ℝ} {v : E} {τ : ℝ} (h : normalCoordDeriv f p s (v, τ) = 0) :
    τ = 0 ∧ v + s • fderiv ℝ (normal f) p v = 0 ∧ fderiv ℝ f p v = 0 := by
  rw [normalCoordDeriv_apply] at h
  have h1 : v + (s • fderiv ℝ (normal f) p v + τ • normal f p) = 0 := congrArg Prod.fst h
  have h2 : fderiv ℝ f p v = 0 := congrArg Prod.snd h
  have ho := normal_orthogonal f p h2
  have hd := inner_normal_fderiv hf hp v
  have hi := congrArg (fun y => ⟪normal f p, y⟫_ℝ) h1
  simp only [inner_add_right, inner_smul_right, ho, hd, inner_normal_self f hp, inner_zero_right,
    mul_zero, mul_one, zero_add] at hi
  refine ⟨hi, ?_, h2⟩
  rw [hi, zero_smul, add_zero] at h1
  exact h1

/-- On the level itself the differential is injective. -/
theorem normalCoordDeriv_injective_zero (hf : ContDiff ℝ ∞ f) {p : E}
    (hp : 0 < ‖fderiv ℝ f p‖) : Injective (normalCoordDeriv f p 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, τ⟩ h
  obtain ⟨hτ, hv, _⟩ := normalCoordDeriv_kernel hf hp h
  rw [zero_smul, add_zero] at hv
  rw [hτ, hv]
  rfl

/-- A smooth local inverse of the normal coordinate map at any point where
its differential is injective. -/
theorem exists_local_inverse (hf : ContDiff ℝ ∞ f) {p : E} (hp : 0 < ‖fderiv ℝ f p‖)
    (s : ℝ) (hinj : Injective (normalCoordDeriv f p s)) :
    ∃ G : E × ℝ → E × ℝ, ContDiffAt ℝ ∞ G (normalCoord f (p, s)) ∧
      G (normalCoord f (p, s)) = (p, s) ∧
      (∀ᶠ x in 𝓝 (p, s), G (normalCoord f x) = x) ∧
      (∀ᶠ y in 𝓝 (normalCoord f (p, s)), normalCoord f (G y) = y) := by
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (normalCoordDeriv f p s).toLinearMap hinj).toContinuousLinearEquiv
  have he : normalCoordDeriv f p s = e.toContinuousLinearMap := by ext v <;> rfl
  have hc := contDiffAt_normalCoord hf hp s
  have hd : HasFDerivAt (normalCoord f) (e : E × ℝ →L[ℝ] E × ℝ) (p, s) := by
    rw [← he]
    exact hasFDerivAt_normalCoord hf hp s
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd hn
  exact ⟨hc.localInverse hd hn, hc.to_localInverse hd hn, hc.localInverse_apply_image hd hn,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

theorem dist_normal_point {p : E} (hp : 0 < ‖fderiv ℝ f p‖) (s : ℝ) :
    dist (p + s • normal f p) p = |s| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal f hp, mul_one, Real.norm_eq_abs]

theorem fderiv_normal_self (f : E → ℝ) {p : E} (hp : 0 < ‖fderiv ℝ f p‖) :
    fderiv ℝ f p (normal f p) = ‖fderiv ℝ f p‖ := by
  rw [← inner_scalarGradient, normal, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_scalarGradient]
  field_simp

theorem hasDerivAt_comp_of_eq {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : F → F'} {g' : F →L[ℝ] F'} {l : ℝ → F}
    {l' : F} {y : F} (hg : HasFDerivAt g g' y) (hl : HasDerivAt l l' 0) (h0 : l 0 = y) :
    HasDerivAt (fun t => g (l t)) (g' l') 0 := by
  subst h0
  exact hg.comp_hasDerivAt 0 hl

theorem eventually_comp_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : X → Y} {x : X} {y : Y} {P : Y → Prop} (hl : ContinuousAt l x) (h0 : l x = y)
    (h : ∀ᶠ w in 𝓝 y, P w) : ∀ᶠ t in 𝓝 x, P (l t) := by
  subst h0
  exact hl.eventually h

section Level
variable {S : Set E} {R : ℝ}
variable (hf : ContDiff ℝ ∞ f) (hS : IsCompact S) (hSf : ∀ x, x ∈ S ↔ f x = 0)
  (hreg : ∀ x ∈ S, 0 < ‖fderiv ℝ f x‖) (hreach : HasReach S R)

include hf hS hSf hreg in
/-- Uniqueness, used once: short normal segments realize the distance. -/
theorem exists_local_ray {p : E} (hp : p ∈ S) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → infDist (p + t • normal f p) S = |t| := by
  have hpr := hreg p hp
  have hp0 := (hSf p).mp hp
  obtain ⟨G, -, -, hleft, -⟩ :=
    exists_local_inverse hf hpr 0 (normalCoordDeriv_injective_zero hf hpr)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hleft
  refine ⟨ε/2, by positivity, fun t ht => ?_⟩
  obtain ⟨q, hq, hqd⟩ := hS.exists_infDist_eq_dist ⟨p, hp⟩ (p + t • normal f p)
  have hqr := hreg q hq
  have hq0 := (hSf q).mp hq
  have hmin : ∀ y, f y = 0 → dist (p + t • normal f p) q ≤ dist (p + t • normal f p) y :=
    fun y hy => by
      rw [← hqd]
      exact infDist_le_dist_of_mem ((hSf y).mpr hy)
  obtain ⟨t', ht', habs⟩ := normal_direction_of_level_minimizer hf hqr hq0 hmin
  have hzp : dist (p + t • normal f p) p = |t| := dist_normal_point hpr t
  have hzq : dist (p + t • normal f p) q ≤ |t| := by
    rw [← hqd, ← hzp]
    exact infDist_le_dist_of_mem hp
  have hqp : dist q p ≤ 2 * |t| := by
    have h3 := dist_triangle q (p + t • normal f p) p
    rw [dist_comm q (p + t • normal f p)] at h3
    linarith
  have h1 : G (normalCoord f (q, t')) = (q, t') := by
    apply hball
    rw [Prod.dist_eq]
    exact max_lt (by linarith) (by rw [Real.dist_eq, sub_zero, habs]; linarith)
  have h2 : G (normalCoord f (p, t)) = (p, t) := by
    apply hball
    rw [Prod.dist_eq, dist_self]
    exact max_lt hε (by rw [Real.dist_eq, sub_zero]; linarith)
  have heq : normalCoord f (q, t') = normalCoord f (p, t) := by
    change (q + t' • normal f q, f q) = (p + t • normal f p, f p)
    rw [← ht', hq0, hp0]
  have hqt : (q, t') = (p, t) := by rw [← h1, heq, h2]
  have hqp' : q = p := congrArg Prod.fst hqt
  rw [hqd, hqp', hzp]

include hf hS hSf hreg hreach in
/-- Every normal segment shorter than the reach realizes the distance. -/
theorem infDist_normal_ray {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    infDist (p + s • normal f p) S = |s| := by
  have hpr := hreg p hp
  obtain ⟨δ, hδ, hloc⟩ := exists_local_ray hf hS hSf hreg hp
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg s) hs
  have hd0 : 0 < min (δ/2) (R/2) := lt_min (by positivity) (by positivity)
  have hdδ : min (δ/2) (R/2) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdR : min (δ/2) (R/2) < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · have hu : ‖-normal f p‖ = 1 := by rw [norm_neg, norm_normal f hpr]
    have hstart : infDist (p + min (δ/2) (R/2) • (-normal f p)) S = min (δ/2) (R/2) := by
      have h := hloc (-min (δ/2) (R/2)) (by rw [abs_neg, abs_of_pos hd0]; exact hdδ)
      rw [abs_neg, abs_of_pos hd0] at h
      rw [smul_neg, ← neg_smul]
      exact h
    have h := NearestPoint.infDist_unit_ray hS R hreach hp hu hd0 hdR hstart (-s)
      ⟨by linarith, by rw [abs_of_neg hneg] at hs; exact hs⟩
    rw [neg_smul_neg] at h
    rw [h, abs_of_neg hneg]
  · rw [hzero, zero_smul, add_zero, abs_zero]
    exact infDist_zero_of_mem hp
  · have hu := norm_normal f hpr
    have hstart : infDist (p + min (δ/2) (R/2) • normal f p) S = min (δ/2) (R/2) := by
      have h := hloc (min (δ/2) (R/2)) (by rw [abs_of_pos hd0]; exact hdδ)
      rwa [abs_of_pos hd0] at h
    have h := NearestPoint.infDist_unit_ray hS R hreach hp hu hd0 hdR hstart s
      ⟨hpos, by rwa [abs_of_pos hpos] at hs⟩
    rw [h, abs_of_pos hpos]

include hf hS hSf hreg hreach in
theorem mem_thickening_normal {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    p + s • normal f p ∈ thickening R S :=
  (mem_thickening_iff_infDist_lt ⟨p, hp⟩).mpr
    (by rw [infDist_normal_ray hf hS hSf hreg hreach hp hs]; exact hs)

include hf hSf hreg hreach in
/-- The nearest point of a point in normal coordinates is its base point. -/
theorem extension_normal {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    NearestPoint.extension hS R (p + s • normal f p) = p := by
  have hz := mem_thickening_normal hf hS hSf hreg hreach hp hs
  obtain ⟨y, _, huniq⟩ := hreach _ hz
  have h1 := huniq (NearestPoint.extension hS R (p + s • normal f p))
    ⟨extension_mem hS hz, dist_extension hS hz⟩
  have h2 := huniq p ⟨hp, by
    rw [dist_normal_point (hreg p hp), infDist_normal_ray hf hS hSf hreg hreach hp hs]⟩
  rw [h1, h2]

include hf hSf hreg in
/-- Every point of the tube has normal coordinates over its nearest point. -/
theorem exists_normal_coordinates {z : E} (hz : z ∈ thickening R S) :
    ∃ t : ℝ, z = NearestPoint.extension hS R z + t • normal f (NearestPoint.extension hS R z) ∧
      |t| = infDist z S := by
  have hq := extension_mem hS hz
  have hd := dist_extension hS hz
  have hmin : ∀ y, f y = 0 → dist z (NearestPoint.extension hS R z) ≤ dist z y := fun y hy => by
    rw [hd]
    exact infDist_le_dist_of_mem ((hSf y).mpr hy)
  obtain ⟨t, ht, habs⟩ := normal_direction_of_level_minimizer hf (hreg _ hq) ((hSf _).mp hq) hmin
  exact ⟨t, ht, habs.trans hd⟩

/-- The signed height of a point over its nearest point. -/
def signedDepth (f : E → ℝ) (hS : IsCompact S) (R : ℝ) (z : E) : ℝ :=
  ⟪z - NearestPoint.extension hS R z, normal f (NearestPoint.extension hS R z)⟫_ℝ

include hf hSf hreg in
theorem signedDepth_spec {z : E} (hz : z ∈ thickening R S) :
    z = NearestPoint.extension hS R z +
        signedDepth f hS R z • normal f (NearestPoint.extension hS R z) ∧
      |signedDepth f hS R z| = infDist z S := by
  obtain ⟨t, ht, habs⟩ := exists_normal_coordinates hf hS hSf hreg hz
  have hq := extension_mem hS hz
  have hsd : signedDepth f hS R z = t := by
    have h1 : z - NearestPoint.extension hS R z = t • normal f (NearestPoint.extension hS R z) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [ht]
      abel
    unfold signedDepth
    rw [h1, inner_smul_left, inner_normal_self f (hreg _ hq)]
    simp
  rw [hsd]
  exact ⟨ht, habs⟩

include hf hSf hreg hreach in
theorem signedDepth_normal {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    signedDepth f hS R (p + s • normal f p) = s := by
  unfold signedDepth
  rw [extension_normal hf hS hSf hreg hreach hp hs, add_sub_cancel_left, inner_smul_left,
    inner_normal_self f (hreg p hp)]
  simp

include hf hS hSf hreg hreach in
/-- The differential of the normal coordinate map is injective on the whole
tube of the reach radius. The Lipschitz bound of the nearest projection
replaces any curvature estimate. -/
theorem normalCoordDeriv_injective {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    Injective (normalCoordDeriv f p s) := by
  have hpr := hreg p hp
  have hp0 := (hSf p).mp hp
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg s) hs
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, τ⟩ h
  obtain ⟨hτ, hv, hdf⟩ := normalCoordDeriv_kernel hf hpr h
  suffices hv0 : v = 0 by
    rw [hτ, hv0]
    rfl
  obtain ⟨G, hG, hGp, -, hright⟩ :=
    exists_local_inverse hf hpr 0 (normalCoordDeriv_injective_zero hf hpr)
  have hH0 : normalCoord f (p, 0) = (p, 0) := by
    change (p + (0:ℝ) • normal f p, f p) = (p, 0)
    rw [zero_smul, add_zero, hp0]
  rw [hH0] at hG hGp hright
  have hGd : HasFDerivAt G (fderiv ℝ G (p, 0)) (p, 0) :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => normalCoord f (G y))
      ((normalCoordDeriv f p 0).comp (fderiv ℝ G (p, 0))) (p, 0) := by
    have hH : HasFDerivAt (normalCoord f) (normalCoordDeriv f p 0) (G (p, 0)) := by
      rw [hGp]
      exact hasFDerivAt_normalCoord hf hpr 0
    exact hH.comp (p, 0) hGd
  have hid : HasFDerivAt (fun y => normalCoord f (G y)) (ContinuousLinearMap.id ℝ (E × ℝ))
      (p, 0) := (hasFDerivAt_id (p, (0:ℝ))).congr_of_eventuallyEq hright
  have hBv : fderiv ℝ G (p, 0) (v, 0) = (v, 0) := by
    have he := congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L (v, 0)) (hcomp.unique hid)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at he
    apply normalCoordDeriv_injective_zero hf hpr
    rw [he, normalCoordDeriv_apply, hdf]
    simp
  have hline : HasDerivAt (fun t : ℝ => ((p + t • v, (0:ℝ)) : E × ℝ)) (v, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    exact h1.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hline0 : ((p + (0:ℝ) • v, (0:ℝ)) : E × ℝ) = (p, 0) := by simp
  have hΦ : HasDerivAt (fun t : ℝ => G (p + t • v, 0)) (v, 0) 0 := by
    have h3 := hasDerivAt_comp_of_eq hGd hline hline0
    rw [hBv] at h3
    exact h3
  have hc : HasDerivAt (fun t : ℝ => (G (p + t • v, 0)).1) v 0 :=
    hasDerivAt_comp_of_eq (g := Prod.fst) (g' := ContinuousLinearMap.fst ℝ E ℝ)
      hasFDerivAt_fst hΦ rfl
  have hc0 : (G (p + (0:ℝ) • v, 0)).1 = p := by rw [hline0, hGp]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), normalCoord f (G (p + t • v, 0)) = (p + t • v, 0) := by
    have hcont : ContinuousAt (fun t : ℝ => ((p + t • v, (0:ℝ)) : E × ℝ)) 0 := hline.continuousAt
    exact eventually_comp_of_eq hcont hline0 hright
  have hevS : ∀ᶠ t in 𝓝 (0:ℝ), (G (p + t • v, 0)).1 ∈ S := by
    filter_upwards [hev] with t ht
    exact (hSf _).mpr (congrArg Prod.snd ht)
  have hz : HasDerivAt (fun t : ℝ => (G (p + t • v, 0)).1 +
      s • normal f (G (p + t • v, 0)).1) 0 0 := by
    have hNc : HasDerivAt (fun t : ℝ => normal f (G (p + t • v, 0)).1)
        (fderiv ℝ (normal f) p v) 0 :=
      hasDerivAt_comp_of_eq (hasFDerivAt_normal hf hpr) hc hc0
    have h3 := hc.add (hNc.const_smul s)
    rw [hv] at h3
    exact h3
  have hrR : (|s| + R)/2 < R := by linarith
  have hsr : |s| < (|s| + R)/2 := by linarith
  have hlip := NearestPoint.lipschitzOnWith_extension_of_reach hS R hR hreach hrR
  have hp' : (G (p + (0:ℝ) • v, 0)).1 ∈ S := by rw [hc0]; exact hp
  have hbound : ∀ᶠ t in 𝓝 (0:ℝ), ‖(G (p + t • v, 0)).1 - (G (p + (0:ℝ) • v, 0)).1‖ ≤
      (R/(R - (|s| + R)/2)) *
        ‖((G (p + t • v, 0)).1 + s • normal f (G (p + t • v, 0)).1) -
          ((G (p + (0:ℝ) • v, 0)).1 + s • normal f (G (p + (0:ℝ) • v, 0)).1)‖ := by
    filter_upwards [hevS] with t ht
    have hzt : (G (p + t • v, 0)).1 + s • normal f (G (p + t • v, 0)).1 ∈
        thickening ((|s| + R)/2) S :=
      (mem_thickening_iff_infDist_lt ⟨p, hp⟩).mpr
        (by rw [infDist_normal_ray hf hS hSf hreg hreach ht hs]; exact hsr)
    have hz0 : (G (p + (0:ℝ) • v, 0)).1 + s • normal f (G (p + (0:ℝ) • v, 0)).1 ∈
        thickening ((|s| + R)/2) S :=
      (mem_thickening_iff_infDist_lt ⟨p, hp⟩).mpr
        (by rw [infDist_normal_ray hf hS hSf hreg hreach hp' hs]; exact hsr)
    have hd := hlip.dist_le_mul _ hzt _ hz0
    rw [extension_normal hf hS hSf hreg hreach ht hs,
      extension_normal hf hS hSf hreg hreach hp' hs] at hd
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd
  have hzo := hasDerivAt_iff_isLittleO_nhds_zero.mp hz
  have hzo' : (fun t : ℝ => ((G (p + t • v, 0)).1 + s • normal f (G (p + t • v, 0)).1) -
      ((G (p + (0:ℝ) • v, 0)).1 + s • normal f (G (p + (0:ℝ) • v, 0)).1)) =o[𝓝 0]
        fun t : ℝ => t := by
    simpa using hzo
  have hO : (fun t : ℝ => (G (p + t • v, 0)).1 - (G (p + (0:ℝ) • v, 0)).1) =O[𝓝 0]
      (fun t : ℝ => ((G (p + t • v, 0)).1 + s • normal f (G (p + t • v, 0)).1) -
        ((G (p + (0:ℝ) • v, 0)).1 + s • normal f (G (p + (0:ℝ) • v, 0)).1)) :=
    Asymptotics.IsBigO.of_bound _ hbound
  have hc' : HasDerivAt (fun t : ℝ => (G (p + t • v, 0)).1) 0 0 :=
    hasDerivAt_iff_isLittleO_nhds_zero.mpr (by simpa using hO.trans_isLittleO hzo')
  exact hc.unique hc'

include hf hSf hreg hreach in
/-- The nearest projection is smooth at every point of the open tube of
the reach radius. -/
theorem contDiffAt_extension {z₀ : E} (hz₀ : z₀ ∈ thickening R S) :
    ContDiffAt ℝ ∞ (NearestPoint.extension hS R) z₀ := by
  have hq₀S := extension_mem hS hz₀
  obtain ⟨t₀, hrep, habs⟩ := exists_normal_coordinates hf hS hSf hreg hz₀
  have ht₀ : |t₀| < R := by
    rw [habs]
    exact (mem_thickening_iff_infDist_lt ⟨_, hq₀S⟩).mp hz₀
  have hqr := hreg _ hq₀S
  obtain ⟨G, hG, hGp, -, hright⟩ := exists_local_inverse hf hqr t₀
    (normalCoordDeriv_injective hf hS hSf hreg hreach hq₀S ht₀)
  have hH : normalCoord f (NearestPoint.extension hS R z₀, t₀) = (z₀, 0) := by
    change (NearestPoint.extension hS R z₀ + t₀ • normal f (NearestPoint.extension hS R z₀),
      f (NearestPoint.extension hS R z₀)) = (z₀, 0)
    rw [← hrep, (hSf _).mp hq₀S]
  rw [hH] at hG hGp hright
  have hinc : ContDiffAt ℝ ∞ (fun z : E => ((z, (0:ℝ)) : E × ℝ)) z₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp : ContDiffAt ℝ ∞ (fun z : E => G (z, 0)) z₀ :=
    (show ContDiffAt ℝ ∞ G ((fun z : E => ((z, (0:ℝ)) : E × ℝ)) z₀) from hG).comp z₀ hinc
  have hev1 : ∀ᶠ z in 𝓝 z₀, normalCoord f (G (z, 0)) = (z, 0) :=
    eventually_comp_of_eq hinc.continuousAt rfl hright
  have hev2 : ∀ᶠ z in 𝓝 z₀, |(G (z, 0)).2| < R := by
    have hc : ContinuousAt (fun z : E => |(G (z, 0)).2|) z₀ :=
      (continuous_abs.comp continuous_snd).continuousAt.comp hcomp.continuousAt
    have h0 : |(G (z₀, 0)).2| < R := by rw [hGp]; exact ht₀
    exact eventually_comp_of_eq hc rfl (eventually_lt_nhds h0)
  have heq : NearestPoint.extension hS R =ᶠ[𝓝 z₀] fun z => (G (z, 0)).1 := by
    filter_upwards [hev1, hev2] with z h1 h2
    have hq : (G (z, 0)).1 ∈ S := (hSf _).mpr (congrArg Prod.snd h1)
    have hzrep : (G (z, 0)).1 + (G (z, 0)).2 • normal f (G (z, 0)).1 = z := congrArg Prod.fst h1
    calc NearestPoint.extension hS R z
        = NearestPoint.extension hS R ((G (z, 0)).1 + (G (z, 0)).2 • normal f (G (z, 0)).1) := by
          rw [hzrep]
      _ = (G (z, 0)).1 := extension_normal hf hS hSf hreg hreach hq h2
  exact (contDiffAt_fst.comp z₀ hcomp).congr_of_eventuallyEq heq

include hf hSf hreg hreach in
/-- The nearest projection onto a compact regular level is smooth on the
whole open tube of the reach radius. -/
theorem contDiffOn_extension :
    ContDiffOn ℝ ∞ (NearestPoint.extension hS R) (thickening R S) :=
  fun _ hz => (contDiffAt_extension hf hS hSf hreg hreach hz).contDiffWithinAt

include hf hSf hreg hreach in
/-- The signed height is smooth on the tube. -/
theorem contDiffOn_signedDepth : ContDiffOn ℝ ∞ (signedDepth f hS R) (thickening R S) := by
  intro z hz
  have hπ := contDiffAt_extension hf hS hSf hreg hreach hz
  have hN : ContDiffAt ℝ ∞ (fun z => normal f (NearestPoint.extension hS R z)) z :=
    (contDiffAt_normal hf (hreg _ (extension_mem hS hz))).comp z hπ
  exact ((contDiffAt_id.sub hπ).inner ℝ hN).contDiffWithinAt

include hf in
/-- Near a level point the function has the sign of the normal height. -/
theorem exists_local_sign {p : E} (hp0 : f p = 0) (hpr : 0 < ‖fderiv ℝ f p‖) :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      0 < f (p + τ • normal f p) ∧ f (p + (-τ) • normal f p) < 0 := by
  have hline : HasDerivAt (fun t : ℝ => p + t • normal f p) (normal f p) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (normal f p)).const_add p
  have hφ : HasDerivAt (fun t : ℝ => f (p + t • normal f p)) ‖fderiv ℝ f p‖ 0 := by
    have h := hasDerivAt_comp_of_eq (hf.differentiable (by simp) p).hasFDerivAt hline (by simp)
    rwa [fderiv_normal_self f hpr] at h
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hφ).def (half_pos hpr)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨ε, hε, fun τ hτ hτε => ?_⟩
  have h1 := hball (y := τ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ]; exact hτε)
  have h2 := hball (y := -τ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hτ]; exact hτε)
  simp only [zero_add, zero_smul, add_zero, hp0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_neg] at h1 h2
  rw [abs_of_pos hτ] at h1 h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  constructor
  · nlinarith [h1'.1, mul_pos hτ hpr]
  · nlinarith [h2'.2, mul_pos hτ hpr]

include hf hS hSf hreg hreach in
/-- On a normal segment shorter than the reach the function has the sign
of the height. -/
theorem sign_normal {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    (0 < s → 0 < f (p + s • normal f p)) ∧ (s < 0 → f (p + s • normal f p) < 0) := by
  have hpr := hreg p hp
  have hp0 := (hSf p).mp hp
  obtain ⟨ε, hε, hloc⟩ := exists_local_sign hf hp0 hpr
  have hcont : Continuous (fun t : ℝ => f (p + t • normal f p)) :=
    hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hnz : ∀ t : ℝ, |t| < R → t ≠ 0 → f (p + t • normal f p) ≠ 0 := by
    intro t ht ht0 h0
    have h1 := infDist_normal_ray hf hS hSf hreg hreach hp ht
    rw [infDist_zero_of_mem ((hSf _).mpr h0)] at h1
    exact ht0 (abs_eq_zero.mp h1.symm)
  constructor
  · intro hpos
    by_contra hcon
    have hτ : 0 < min (ε/2) (s/2) := lt_min (by positivity) (by positivity)
    have hτε : min (ε/2) (s/2) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hτs : min (ε/2) (s/2) ≤ s := (min_le_right _ _).trans (by linarith)
    have h1 := (hloc _ hτ hτε).1
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hτs hcont.continuousOn
      (show (0:ℝ) ∈ Icc (f (p + s • normal f p)) (f (p + min (ε/2) (s/2) • normal f p)) from
        ⟨not_lt.mp hcon, h1.le⟩)
    have htpos : 0 < t := lt_of_lt_of_le hτ ht.1
    exact hnz t (by rw [abs_of_pos htpos]; rw [abs_of_pos hpos] at hs; linarith [ht.2])
      htpos.ne' ht0
  · intro hneg
    by_contra hcon
    have hτ : 0 < min (ε/2) (-s/2) := lt_min (by positivity) (by linarith)
    have hτε : min (ε/2) (-s/2) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hτs : s ≤ -min (ε/2) (-s/2) := by linarith [min_le_right (ε/2) (-s/2)]
    have h1 := (hloc _ hτ hτε).2
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hτs hcont.continuousOn
      (show (0:ℝ) ∈ Icc (f (p + (-min (ε/2) (-s/2)) • normal f p)) (f (p + s • normal f p)) from
        ⟨h1.le, not_lt.mp hcon⟩)
    have htneg : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
    exact hnz t (by rw [abs_of_neg htneg]; rw [abs_of_neg hneg] at hs; linarith [ht.1])
      htneg.ne ht0

include hf hS hSf hreg hreach in
/-- Inside the level the signed height is the negative distance. -/
theorem signedDepth_of_nonpos {z : E} (hz : z ∈ thickening R S) (hfz : f z ≤ 0) :
    signedDepth f hS R z = -infDist z S := by
  obtain ⟨hrep, habs⟩ := signedDepth_spec hf hS hSf hreg hz
  have hq := extension_mem hS hz
  have hlt : |signedDepth f hS R z| < R := by
    rw [habs]
    exact (mem_thickening_iff_infDist_lt ⟨_, hq⟩).mp hz
  have hle : signedDepth f hS R z ≤ 0 := by
    by_contra hcon
    have h1 := (sign_normal hf hS hSf hreg hreach hq hlt).1 (not_le.mp hcon)
    rw [← hrep] at h1
    linarith
  rw [← habs, abs_of_nonpos hle, neg_neg]

include hf hS hSf hreg hreach in
/-- Points of negative signed height are strictly inside the level. -/
theorem neg_of_signedDepth_neg {z : E} (hz : z ∈ thickening R S)
    (hsd : signedDepth f hS R z < 0) : f z < 0 := by
  obtain ⟨hrep, habs⟩ := signedDepth_spec hf hS hSf hreg hz
  have hq := extension_mem hS hz
  have hlt : |signedDepth f hS R z| < R := by
    rw [habs]
    exact (mem_thickening_iff_infDist_lt ⟨_, hq⟩).mp hz
  have h1 := (sign_normal hf hS hSf hreg hreach hq hlt).2 hsd
  rwa [← hrep] at h1

end Level

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.exists_local_ray,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.infDist_normal_ray,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.extension_normal,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.normalCoordDeriv_injective,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiffOn_extension,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiffOn_signedDepth,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.sign_normal,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.signedDepth_of_nonpos,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.neg_of_signedDepth_neg] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
