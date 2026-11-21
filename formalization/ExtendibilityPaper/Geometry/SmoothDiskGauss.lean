import ExtendibilityPaper.Geometry.SmoothDiskRecipe
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.GraphLensGaussHomotopy
import ExtendibilityPaper.Geometry.GraphLensGaussInterior
import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic

/-!
# The Gauss map of a smooth embedded disk detects its physical interior

For a smooth embedding `F` of the closed unit `d`-disk and a point `x` off the
embedded sphere `F(∂D)`, the normalized displacement map
`p ↦ (F p - x)/‖F p - x‖` on the standard sphere is nullhomotopic exactly when
`x` is not in the physical interior `interior F.image`.

* Outside the image the disk itself fills the sphere map avoiding `x`, and a
  radial contraction gives a nullhomotopy.
* At an interior point `x = F y₀` we shrink radially towards `y₀`, compare with
  the invertible derivative `e = dF_{y₀}` by a linear homotopy (the little-o
  estimate keeps the interpolation nonvanishing), and finally deform
  `e (p - y₀)` to `e p`. So the Gauss map is homotopic to the homeomorphism
  `u ↦ normalize (e u)` of the unit sphere composed with the canonical
  parametrization; the identity of the sphere is not nullhomotopic, hence neither
  is the Gauss map.

The derivative is the invertible within-derivative of the ambient representative
supplied by `exists_ambientMap_derivative_equiv`.
-/

noncomputable section
open Set Metric Topology unitInterval
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskGauss

open MicroRecipe

section Generic

variable {X : Type*} [TopologicalSpace X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A nonvanishing homotopy of vector-valued maps gives a homotopy of the
corresponding normalized displacement maps. -/
theorem gaussMap_homotopic (g : C(I × X, V)) (hne : ∀ z, g z ≠ 0)
    (f0 f1 : C(X, V)) (x0 x1 : V)
    (h0 : ∀ p, f0 p - x0 = g (0, p)) (h1 : ∀ p, f1 p - x1 = g (1, p))
    (n0 : ∀ p, f0 p ≠ x0) (n1 : ∀ p, f1 p ≠ x1) :
    (gaussMap f0 x0 n0).Homotopic (gaussMap f1 x1 n1) :=
  ⟨{ toFun := fun z => ⟨NormedSpace.normalize (g z), NormedSpace.norm_normalize (hne z)⟩
     continuous_toFun := by
       apply Continuous.subtype_mk
       exact (g.continuous.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hne z))).smul g.continuous
     map_zero_left := fun p => by
       apply Subtype.ext
       change NormedSpace.normalize (g (0, p)) = NormedSpace.normalize (f0 p - x0)
       rw [h0]
     map_one_left := fun p => by
       apply Subtype.ext
       change NormedSpace.normalize (g (1, p)) = NormedSpace.normalize (f1 p - x1)
       rw [h1] }⟩

end Generic

/-- The unit sphere of the ambient Euclidean space, as a norm-subtype (the target
type of `gaussMap`). -/
abbrev Sph (d : ℕ) := {v : Ambient d // ‖v‖ = 1}

variable {d : ℕ} [NeZero d]

/-- The canonical parametrization of the norm-subtype sphere by the standard
`Metric.sphere` used as the boundary of the round ball. -/
def sphereParam (d : ℕ) : RoundBall.Boundary d ≃ₜ Sph d where
  toFun p := ⟨p.val, mem_sphere_zero_iff_norm.mp p.property⟩
  invFun v := ⟨v.val, mem_sphere_zero_iff_norm.mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The direction map of an invertible linear map is a homeomorphism of the unit
sphere. -/
def directionHomeo (e : Ambient d ≃L[ℝ] Ambient d) : Sph d ≃ₜ Sph d where
  toFun u := ⟨NormedSpace.normalize (e u.val), NormedSpace.norm_normalize (by
    intro h
    have := (e.map_eq_zero_iff).mp h
    have h1 := u.property
    rw [this, norm_zero] at h1
    exact zero_ne_one h1)⟩
  invFun v := ⟨NormedSpace.normalize (e.symm v.val), NormedSpace.norm_normalize (by
    intro h
    have := (e.symm.map_eq_zero_iff).mp h
    have h1 := v.property
    rw [this, norm_zero] at h1
    exact zero_ne_one h1)⟩
  left_inv u := by
    apply Subtype.ext
    have hpos : 0 < ‖e u.val‖ := norm_pos_iff.mpr (by
      intro h
      have := (e.map_eq_zero_iff).mp h
      have h1 := u.property
      rw [this, norm_zero] at h1
      exact zero_ne_one h1)
    show NormedSpace.normalize (e.symm (NormedSpace.normalize (e u.val))) = u.val
    have h : e.symm (NormedSpace.normalize (e u.val)) = ‖e u.val‖⁻¹ • u.val := by
      simp [NormedSpace.normalize]
    rw [h, NormedSpace.normalize_smul_of_pos (inv_pos.mpr hpos)]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one u.property
  right_inv v := by
    apply Subtype.ext
    have hpos : 0 < ‖e.symm v.val‖ := norm_pos_iff.mpr (by
      intro h
      have := (e.symm.map_eq_zero_iff).mp h
      have h1 := v.property
      rw [this, norm_zero] at h1
      exact zero_ne_one h1)
    show NormedSpace.normalize (e (NormedSpace.normalize (e.symm v.val))) = v.val
    have h : e (NormedSpace.normalize (e.symm v.val)) = ‖e.symm v.val‖⁻¹ • v.val := by
      simp [NormedSpace.normalize]
    rw [h, NormedSpace.normalize_smul_of_pos (inv_pos.mpr hpos)]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one v.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hne : ∀ u : Sph d, e u.val ≠ 0 := by
      intro u h
      have := (e.map_eq_zero_iff).mp h
      have h1 := u.property
      rw [this, norm_zero] at h1
      exact zero_ne_one h1
    exact ((e.continuous.comp continuous_subtype_val).norm.inv₀
      (fun u => norm_ne_zero_iff.mpr (hne u))).smul (e.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hne : ∀ u : Sph d, e.symm u.val ≠ 0 := by
      intro u h
      have := (e.symm.map_eq_zero_iff).mp h
      have h1 := u.property
      rw [this, norm_zero] at h1
      exact zero_ne_one h1
    exact ((e.symm.continuous.comp continuous_subtype_val).norm.inv₀
      (fun u => norm_ne_zero_iff.mpr (hne u))).smul
        (e.symm.continuous.comp continuous_subtype_val)

end ExtendibilityPaper.Geometry.SmoothDiskGauss

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open MicroRecipe SmoothDiskGauss

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The restriction of the disk map to the standard sphere, as a continuous map. -/
def boundaryContinuous : C(RoundBall.Boundary d, Ambient d) :=
  ⟨fun p => F.boundaryMap p, F.boundaryMap.contMDiff.continuous⟩

@[simp] theorem boundaryContinuous_apply (p : RoundBall.Boundary d) :
    F.boundaryContinuous p = F.ambientMap p.val := by
  change F.map (RoundBall.boundaryInclusion d p) = _
  exact (F.ambientMap_coe (RoundBall.boundaryInclusion d p)).symm

/-- The literal Gauss map of the embedded sphere `F|∂D` at a point `x` off it. -/
def gaussBoundary (x : Ambient d) (hx : x ∉ range F.boundaryMap) :
    C(RoundBall.Boundary d, Sph d) :=
  gaussMap F.boundaryContinuous x (fun p h => hx ⟨p, h⟩)

/-- Continuity of the ambient representative composed with a continuous map
into the closed ball. -/
theorem continuous_ambientMap_comp {Y : Type*} [TopologicalSpace Y] {k : Y → Ambient d}
    (hk : Continuous k) (hmem : ∀ y, k y ∈ closedBall (0 : Ambient d) 1) :
    Continuous fun y => F.ambientMap (k y) :=
  F.contDiffOn_ambientMap.continuousOn.comp_continuous hk hmem

/-! ### Exterior points -/

/-- Off the image, the Gauss map of the boundary sphere is nullhomotopic. -/
theorem gaussBoundary_nullhomotopic_of_not_mem_image (x : Ambient d)
    (hx : x ∉ range F.boundaryMap) (hxi : x ∉ F.image) :
    (F.gaussBoundary x hx).Nullhomotopic := by
  have hav : ∀ z ∈ closedBall (0 : Ambient d) 1, F.ambientMap z - x ≠ 0 := by
    intro z hz h
    apply hxi
    rw [← F.ambientMap_image_closedBall]
    exact ⟨z, hz, sub_eq_zero.mp h⟩
  have hmem : ∀ q : I × RoundBall.Boundary d,
      ((1 - (q.1 : ℝ)) • q.2.val) ∈ closedBall (0 : Ambient d) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp q.2.property, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr q.1.2.2)]
    linarith [q.1.2.1]
  let g : C(I × RoundBall.Boundary d, Ambient d) :=
    ⟨fun q => F.ambientMap ((1 - (q.1 : ℝ)) • q.2.val) - x,
      (F.continuous_ambientMap_comp (by fun_prop) hmem).sub continuous_const⟩
  let c : Ambient d := F.ambientMap 0
  have hc : c - x ≠ 0 := hav 0 (by simp)
  refine ⟨⟨NormedSpace.normalize (c - x), NormedSpace.norm_normalize hc⟩, ?_⟩
  have := gaussMap_homotopic g (fun q => hav _ (hmem q)) F.boundaryContinuous
    (ContinuousMap.const (RoundBall.Boundary d) c) x x
    (by intro p; simp [g]) (by intro p; simp [g, c])
    (fun p h => hx ⟨p, h⟩) (fun p => sub_ne_zero.mp hc)
  refine this.trans ?_
  have hconst : gaussMap (ContinuousMap.const (RoundBall.Boundary d) c) x
      (fun p => sub_ne_zero.mp hc) = ContinuousMap.const _
        ⟨NormedSpace.normalize (c - x), NormedSpace.norm_normalize hc⟩ := by
    ext p; rfl
  rw [hconst]

/-! ### Interior points -/

omit [NeZero d] in
/-- Points `y₀ + s (p - y₀)` with `s ∈ [0,1]` stay in the closed ball. -/
theorem segment_mem_closedBall {y₀ p : Ambient d} (hy : ‖y₀‖ ≤ 1) (hp : ‖p‖ ≤ 1) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : y₀ + s • (p - y₀) ∈ closedBall (0 : Ambient d) 1 := by
  have : y₀ + s • (p - y₀) = (1 - s) • y₀ + s • p := by module
  rw [this, mem_closedBall_zero_iff]
  calc _ ≤ ‖(1 - s) • y₀‖ + ‖s • p‖ := norm_add_le _ _
    _ = (1 - s) * ‖y₀‖ + s * ‖p‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg (by linarith)]
    _ ≤ 1 := by nlinarith [norm_nonneg y₀, norm_nonneg p]

/-- At an interior point, the Gauss map of the boundary sphere is homotopic to the
homeomorphism `u ↦ normalize (dF u)` of the unit sphere composed with the canonical
parametrization of the standard sphere. -/
theorem exists_gaussBoundary_homotopic_homeomorph (x : Ambient d)
    (hx : x ∉ range F.boundaryMap) (hxi : x ∈ interior F.image) :
    ∃ L : Sph d ≃ₜ Sph d, (F.gaussBoundary x hx).Homotopic
      ((L : C(Sph d, Sph d)).comp (sphereParam d : C(RoundBall.Boundary d, Sph d))) := by
  obtain ⟨y₀, hy₀, hxy⟩ : x ∈ F.ambientMap '' ball (0 : Ambient d) 1 := by
    rw [F.ambientMap_image_ball]; exact hxi
  subst hxy
  have hy₀n : ‖y₀‖ < 1 := mem_ball_zero_iff.mp hy₀
  have hy₀c : y₀ ∈ closedBall (0 : Ambient d) 1 := ball_subset_closedBall hy₀
  obtain ⟨e, he⟩ := F.exists_ambientMap_derivative_equiv hy₀c
  have hde : HasFDerivAt F.ambientMap (e : Ambient d →L[ℝ] Ambient d) y₀ :=
    he.hasFDerivAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hy₀) ball_subset_closedBall)
  -- a lower bound for `e`
  set K : ℝ := ‖(e.symm : Ambient d →L[ℝ] Ambient d)‖ + 1 with hKdef
  have hK : 0 < K := by positivity
  have hwK : ∀ w, ‖w‖ ≤ K * ‖e w‖ := by
    intro w
    calc ‖w‖ = ‖e.symm (e w)‖ := by simp
      _ ≤ ‖(e.symm : Ambient d →L[ℝ] Ambient d)‖ * ‖e w‖ := (e.symm : Ambient d →L[ℝ] Ambient d).le_opNorm _
      _ ≤ K * ‖e w‖ := by nlinarith [norm_nonneg (e w)]
  -- the little-o estimate
  have hlo := hde.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  obtain ⟨η, hη, hηest⟩ := Metric.eventually_nhds_iff.mp hlo
  set ε : ℝ := min 1 (η / 4) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε ≤ η / 4 := min_le_right _ _
  have hpn : ∀ p : RoundBall.Boundary d, ‖p.val‖ = 1 := fun p => mem_sphere_zero_iff_norm.mp p.property
  have hwne : ∀ p : RoundBall.Boundary d, p.val - y₀ ≠ 0 := by
    intro p h
    have : p.val = y₀ := sub_eq_zero.mp h
    have h1 := hpn p
    rw [this] at h1
    linarith
  -- stage 1: radial shrink
  have hmem1 : ∀ (s : ℝ) (p : RoundBall.Boundary d), 0 ≤ s → s ≤ 1 →
      y₀ + s • (p.val - y₀) ∈ closedBall (0 : Ambient d) 1 := fun s p h0 h1 =>
    segment_mem_closedBall hy₀n.le (hpn p).le h0 h1
  have hsb : ∀ t : I, ε ≤ 1 - (t : ℝ) * (1 - ε) ∧ 1 - (t : ℝ) * (1 - ε) ≤ 1 := by
    intro t
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith
  have hc1 : Continuous fun q : I × RoundBall.Boundary d =>
      F.ambientMap (y₀ + (1 - (q.1 : ℝ) * (1 - ε)) • (q.2.val - y₀)) :=
    F.continuous_ambientMap_comp (by fun_prop) (fun q =>
      hmem1 _ q.2 (by linarith [(hsb q.1).1]) (hsb q.1).2)
  let g1 : C(I × RoundBall.Boundary d, Ambient d) :=
    ⟨fun q => F.ambientMap (y₀ + (1 - (q.1 : ℝ) * (1 - ε)) • (q.2.val - y₀)) - F.ambientMap y₀,
      hc1.sub continuous_const⟩
  have hne1 : ∀ q, g1 q ≠ 0 := by
    intro q h
    have hs : ε ≤ 1 - (q.1 : ℝ) * (1 - ε) := (hsb q.1).1
    have hz := hmem1 (1 - (q.1 : ℝ) * (1 - ε)) q.2 (by linarith) (hsb q.1).2
    have heq : F.ambientMap (y₀ + (1 - (q.1 : ℝ) * (1 - ε)) • (q.2.val - y₀)) =
        F.ambientMap y₀ := sub_eq_zero.mp h
    have := F.ambientMap_injOn hz hy₀c heq
    have h2 : (1 - (q.1 : ℝ) * (1 - ε)) • (q.2.val - y₀) = 0 := by
      have := add_eq_left.mp this
      exact this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact hwne q.2 h3
  let f1 : C(RoundBall.Boundary d, Ambient d) :=
    ⟨fun p => F.ambientMap (y₀ + ε • (p.val - y₀)),
      F.continuous_ambientMap_comp (by fun_prop) (fun p => hmem1 ε p hε0.le hε1)⟩
  have h0a : ∀ p, F.boundaryContinuous p - F.ambientMap y₀ = g1 (0, p) := by
    intro p; simp [g1]
  have h1a : ∀ p, f1 p - F.ambientMap y₀ = g1 (1, p) := by
    intro p; simp [g1, f1]
  have st1 := gaussMap_homotopic g1 hne1 F.boundaryContinuous f1 (F.ambientMap y₀)
    (F.ambientMap y₀) h0a h1a
    (fun p h => hne1 (0, p) (by rw [← h0a p, h, sub_self]))
    (fun p h => hne1 (1, p) (by rw [← h1a p, h, sub_self]))
  -- stage 2: linear comparison with the derivative
  have hwb : ∀ p : RoundBall.Boundary d, ‖p.val - y₀‖ ≤ 2 := fun p => by
    calc _ ≤ ‖p.val‖ + ‖y₀‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hpn p]
  have hkey : ∀ p : RoundBall.Boundary d,
      ‖(F.ambientMap (y₀ + ε • (p.val - y₀)) - F.ambientMap y₀) - ε • e (p.val - y₀)‖ <
        ε * ‖e (p.val - y₀)‖ := by
    intro p
    have hewpos : 0 < ‖e (p.val - y₀)‖ := norm_pos_iff.mpr (by
      intro h
      exact hwne p ((e.map_eq_zero_iff).mp h))
    have hdist : dist (y₀ + ε • (p.val - y₀)) y₀ < η := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      nlinarith [hwb p, norm_nonneg (p.val - y₀)]
    have h := hηest hdist
    simp only [add_sub_cancel_left, ContinuousLinearEquiv.coe_coe, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hε0] at h
    have hw := hwK (p.val - y₀)
    calc _ ≤ 1 / (2 * K) * (ε * ‖p.val - y₀‖) := h
      _ ≤ 1 / (2 * K) * (ε * (K * ‖e (p.val - y₀)‖)) := by gcongr
      _ = ε * ‖e (p.val - y₀)‖ / 2 := by field_simp
      _ < _ := by linarith [mul_pos hε0 hewpos]
  have hc2 : Continuous fun q : I × RoundBall.Boundary d =>
      (1 - (q.1 : ℝ)) • (F.ambientMap (y₀ + ε • (q.2.val - y₀)) - F.ambientMap y₀) +
        (q.1 : ℝ) • (ε • e (q.2.val - y₀)) := by
    have hq1 : Continuous fun q : I × RoundBall.Boundary d => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hq2 : Continuous fun q : I × RoundBall.Boundary d => q.2.val :=
      continuous_subtype_val.comp continuous_snd
    have hA : Continuous fun q : I × RoundBall.Boundary d =>
        F.ambientMap (y₀ + ε • (q.2.val - y₀)) := f1.continuous.comp continuous_snd
    exact ((continuous_const.sub hq1).smul (hA.sub continuous_const)).add
      (hq1.smul ((e.continuous.comp (hq2.sub continuous_const)).const_smul ε))
  let g2 : C(I × RoundBall.Boundary d, Ambient d) := ⟨_, hc2⟩
  have hne2 : ∀ q, g2 q ≠ 0 := by
    intro q h
    have h' : (1 - (q.1 : ℝ)) • (F.ambientMap (y₀ + ε • (q.2.val - y₀)) - F.ambientMap y₀) +
        (q.1 : ℝ) • (ε • e (q.2.val - y₀)) = 0 := h
    set D := (F.ambientMap (y₀ + ε • (q.2.val - y₀)) - F.ambientMap y₀) - ε • e (q.2.val - y₀)
      with hD
    have hsplit : ε • e (q.2.val - y₀) + (1 - (q.1 : ℝ)) • D = 0 := by
      rw [← h', hD]; module
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hsplit)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0,
      abs_of_nonneg (sub_nonneg.mpr q.1.2.2)] at hnorm
    have := hkey q.2
    have h3 : (1 - (q.1 : ℝ)) * ‖D‖ ≤ ‖D‖ := by nlinarith [q.1.2.1, norm_nonneg D]
    linarith
  let f2 : C(RoundBall.Boundary d, Ambient d) :=
    ⟨fun p => ε • e (p.val - y₀),
      (e.continuous.comp (continuous_subtype_val.sub continuous_const)).const_smul ε⟩
  have h0b : ∀ p, f1 p - F.ambientMap y₀ = g2 (0, p) := by intro p; simp [g2, f1]
  have h1b : ∀ p, f2 p - 0 = g2 (1, p) := by intro p; simp [g2, f2]
  have st2 := gaussMap_homotopic g2 hne2 f1 f2 (F.ambientMap y₀) 0 h0b h1b
    (fun p h => hne2 (0, p) (by rw [← h0b p, h, sub_self]))
    (fun p h => hne2 (1, p) (by rw [← h1b p, h, sub_self]))
  -- stage 3: moving the centre back to the origin
  have hv : ∀ (t : I) (p : RoundBall.Boundary d), p.val - (1 - (t : ℝ)) • y₀ ≠ 0 := by
    intro t p h
    have h1 : p.val = (1 - (t : ℝ)) • y₀ := sub_eq_zero.mp h
    have h2 := hpn p
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h2
    nlinarith [t.2.1, norm_nonneg y₀]
  have hc3 : Continuous fun q : I × RoundBall.Boundary d =>
      ε • e (q.2.val - (1 - (q.1 : ℝ)) • y₀) := by
    have hq1 : Continuous fun q : I × RoundBall.Boundary d => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hq2 : Continuous fun q : I × RoundBall.Boundary d => q.2.val :=
      continuous_subtype_val.comp continuous_snd
    exact (e.continuous.comp (hq2.sub ((continuous_const.sub hq1).smul continuous_const))).const_smul ε
  let g3 : C(I × RoundBall.Boundary d, Ambient d) := ⟨_, hc3⟩
  have hne3 : ∀ q, g3 q ≠ 0 := by
    intro q h
    have h' : ε • e (q.2.val - (1 - (q.1 : ℝ)) • y₀) = 0 := h
    rcases smul_eq_zero.mp h' with h1 | h1
    · exact hε0.ne' h1
    · exact hv q.1 q.2 ((e.map_eq_zero_iff).mp h1)
  let f3 : C(RoundBall.Boundary d, Ambient d) :=
    ⟨fun p => ε • e p.val, (e.continuous.comp continuous_subtype_val).const_smul ε⟩
  have h0c : ∀ p, f2 p - 0 = g3 (0, p) := by intro p; simp [g3, f2]
  have h1c : ∀ p, f3 p - 0 = g3 (1, p) := by intro p; simp [g3, f3]
  have st3 := gaussMap_homotopic g3 hne3 f2 f3 0 0 h0c h1c
    (fun p h => hne3 (0, p) (by rw [← h0c p, h, sub_self]))
    (fun p h => hne3 (1, p) (by rw [← h1c p, h, sub_self]))
  refine ⟨directionHomeo e, ?_⟩
  have hfin : gaussMap f3 0 (fun p h => hne3 (1, p) (by rw [← h1c p, h, sub_self])) =
      ((directionHomeo e : Sph d ≃ₜ Sph d) : C(Sph d, Sph d)).comp
        (sphereParam d : C(RoundBall.Boundary d, Sph d)) := by
    refine ContinuousMap.ext fun p => Subtype.ext ?_
    change NormedSpace.normalize (ε • e p.val - 0) = NormedSpace.normalize (e p.val)
    rw [sub_zero, NormedSpace.normalize_smul_of_pos hε0]
  have hall := st1.trans (st2.trans st3)
  rw [hfin] at hall
  exact hall

/-- Interior points are not nullhomotopic: the Gauss map is homotopic to a
homeomorphism of the unit sphere, and the identity of the sphere is not
nullhomotopic. -/
theorem not_nullhomotopic_gaussBoundary_of_mem_interior (x : Ambient d)
    (hx : x ∉ range F.boundaryMap) (hxi : x ∈ interior F.image) :
    ¬ (F.gaussBoundary x hx).Nullhomotopic := by
  rintro ⟨y, hy⟩
  obtain ⟨L, hL⟩ := F.exists_gaussBoundary_homotopic_homeomorph x hx hxi
  have h1 : (((L : C(Sph d, Sph d))).comp
      (sphereParam d : C(RoundBall.Boundary d, Sph d))).Nullhomotopic := ⟨y, hL.symm.trans hy⟩
  have h2 := (h1.comp_right (L.symm : C(Sph d, Sph d))).comp_left
    ((sphereParam d).symm : C(Sph d, RoundBall.Boundary d))
  have hid : ((L.symm : C(Sph d, Sph d)).comp (((L : C(Sph d, Sph d))).comp
      (sphereParam d : C(RoundBall.Boundary d, Sph d)))).comp
        ((sphereParam d).symm : C(Sph d, RoundBall.Boundary d)) = ContinuousMap.id (Sph d) := by
    refine ContinuousMap.ext fun v => ?_
    show (L.symm (L ((sphereParam d) ((sphereParam d).symm v)))) = v
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  rw [hid] at h2
  exact not_nullhomotopic_id_sphere (F := Ambient d) h2

/-- **Characterization of the physical interior.** For `x` off the embedded
boundary sphere, `x` lies in the interior of the embedded disk exactly when the
Gauss map of `F|∂D` at `x` is not nullhomotopic. -/
theorem mem_interior_image_iff_not_nullhomotopic (x : Ambient d)
    (hx : x ∉ range F.boundaryMap) :
    x ∈ interior F.image ↔ ¬ (F.gaussBoundary x hx).Nullhomotopic := by
  refine ⟨F.not_nullhomotopic_gaussBoundary_of_mem_interior x hx, fun hn => ?_⟩
  by_contra hxi
  by_cases hxm : x ∈ F.image
  · apply hx
    rw [F.boundaryMap_range_eq_frontier, frontier, F.isClosed_image.closure_eq]
    exact ⟨hxm, hxi⟩
  · exact hn (F.gaussBoundary_nullhomotopic_of_not_mem_image x hx hxm)

/-- Points of the physical interior are off the boundary sphere. -/
theorem not_mem_range_boundaryMap_of_mem_interior {x : Ambient d}
    (hxi : x ∈ interior F.image) : x ∉ range F.boundaryMap := by
  rw [F.boundaryMap_range_eq_frontier, frontier]
  exact fun h => h.2 hxi

/-- **The native target region is the manuscript's.** The region `C` of the
recipe configuration consists of the points off `F(∂D)` whose Gauss map is not
nullhomotopic and which lie outside the thickened boundary sphere. -/
theorem mem_configuration_C_iff (i : Fin d) (a : ℝ) (x : Ambient d) :
    x ∈ (F.configuration i a).C ↔ ∃ hx : x ∉ range F.boundaryMap,
      ¬ (F.gaussBoundary x hx).Nullhomotopic ∧ x ∉ thickening a (range F.boundaryMap) := by
  rw [F.configuration_C i a, mem_sdiff]
  constructor
  · rintro ⟨hxi, hxt⟩
    have hx := F.not_mem_range_boundaryMap_of_mem_interior hxi
    exact ⟨hx, (F.mem_interior_image_iff_not_nullhomotopic x hx).mp hxi, hxt⟩
  · rintro ⟨hx, hn, hxt⟩
    exact ⟨(F.mem_interior_image_iff_not_nullhomotopic x hx).mpr hn, hxt⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.gaussMap_homotopic,
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.sphereParam,
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.directionHomeo,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.gaussBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.gaussBoundary_nullhomotopic_of_not_mem_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_gaussBoundary_homotopic_homeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.not_nullhomotopic_gaussBoundary_of_mem_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_interior_image_iff_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_configuration_C_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
