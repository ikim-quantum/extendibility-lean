import ExtendibilityPaper.Geometry.ImmersionTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-! Actual inverse coverage on the inward side of a boundary. A small
linearization error is extended to the whole ambient space; its genuine
homeomorphism inverse stays on the prescribed side of a linear depth
coordinate for every direction in an explicit inward cone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff

namespace ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The actual homeomorphism extension retains the global approximation
estimate, which is needed to locate its inverse on the correct side. -/
theorem exists_homeomorph_extension_with_error {f : E → F} {s : Set E}
    (A : E ≃L[ℝ] F) {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (A : E →L[ℝ] F) s c)
    (hc : Subsingleton E ∨
      lipschitzExtensionConstant F * c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹) :
    ∃ H : E ≃ₜ F, EqOn f H s ∧
      ApproximatesLinearOn H (A : E →L[ℝ] F) univ (lipschitzExtensionConstant F * c) := by
  obtain ⟨u,hu,huf⟩ := hf.lipschitzOnWith.extend_finite_dimension
  let g : E → F := fun x => A x + u x
  have hfg : EqOn f g s := by
    intro x hx
    simp only [g, ← huf hx, Pi.sub_apply, ContinuousLinearEquiv.coe_coe]
    abel
  have hg : ApproximatesLinearOn g (A : E →L[ℝ] F) univ
      (lipschitzExtensionConstant F * c) := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ]
    convert hu using 1
    funext x
    simp only [g, Pi.sub_apply, ContinuousLinearEquiv.coe_coe, add_sub_cancel_left]
  let : FiniteDimensional ℝ E := A.symm.finiteDimensional
  exact ⟨hg.toHomeomorph g hc,hfg,hg⟩

section IdentityEstimate

/-- The inverse of a globally near-identity homeomorphism has a quantitative
displacement estimate, proved from its actual defining equation. -/
theorem inverse_ray_norm_bound (H : E ≃ₜ E) {c : ℝ≥0}
    (hH : ApproximatesLinearOn H (ContinuousLinearMap.id ℝ E) univ c)
    (hc : (c : ℝ) ≤ 1/2) (x v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖H.symm (H x + t • v) - x‖ ≤ 2 * t * ‖v‖ := by
  let w := H.symm (H x + t • v) - x
  have he : ‖t • v - w‖ ≤ (c : ℝ) * ‖w‖ := by
    simpa only [w,H.apply_symm_apply,add_sub_cancel_left,ContinuousLinearMap.id_apply] using
      hH (H.symm (H x + t • v)) (mem_univ _) x (mem_univ _)
  have hh : ‖w‖ ≤ t * ‖v‖ + (c : ℝ) * ‖w‖ := by
    calc
      ‖w‖ = ‖t • v - (t • v - w)‖ := by congr 1; abel
      _ ≤ ‖t • v‖ + ‖t • v - w‖ := norm_sub_le _ _
      _ ≤ t * ‖v‖ + (c : ℝ) * ‖w‖ := by
        rw [norm_smul,Real.norm_of_nonneg ht]
        exact add_le_add_right he _
  have hcn := mul_le_mul_of_nonneg_right hc (norm_nonneg w)
  dsimp only [w] at hh hcn
  nlinarith

/-- Strict inward directions remain strictly inward under the actual
inverse. This is a proved side condition, not a half-space coverage premise. -/
theorem inverse_ray_depth_pos (H : E ≃ₜ E) {c : ℝ≥0}
    (hH : ApproximatesLinearOn H (ContinuousLinearMap.id ℝ E) univ c)
    (hc : (c : ℝ) ≤ 1/2) (ℓ : E →L[ℝ] ℝ) (x v : E)
    (hv : 2 * ‖ℓ‖ * (c : ℝ) * ‖v‖ < ℓ v) {t : ℝ} (ht : 0 < t) :
    0 < ℓ (H.symm (H x + t • v) - x) := by
  let w := H.symm (H x + t • v) - x
  have he : ‖t • v - w‖ ≤ (c : ℝ) * ‖w‖ := by
    simpa only [w,H.apply_symm_apply,add_sub_cancel_left,ContinuousLinearMap.id_apply] using
      hH (H.symm (H x + t • v)) (mem_univ _) x (mem_univ _)
  have hw : ‖w‖ ≤ 2 * t * ‖v‖ := inverse_ray_norm_bound H hH hc x v ht.le
  have hℓ : |t * ℓ v - ℓ w| ≤ ‖ℓ‖ * ((c : ℝ) * (2 * t * ‖v‖)) := by
    calc
      |t * ℓ v - ℓ w| = ‖ℓ (t • v - w)‖ := by
        simp only [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs]
      _ ≤ ‖ℓ‖ * ‖t • v - w‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * ((c : ℝ) * (2 * t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hw c.coe_nonneg))
          (norm_nonneg ℓ)
  have hu := (abs_le.mp hℓ).2
  have hstrict := mul_lt_mul_of_pos_left hv ht
  change 0 < ℓ w
  nlinarith

theorem inverse_ray_depth_nonneg (H : E ≃ₜ E) {c : ℝ≥0}
    (hH : ApproximatesLinearOn H (ContinuousLinearMap.id ℝ E) univ c)
    (hc : (c : ℝ) ≤ 1/2) (ℓ : E →L[ℝ] ℝ) (x v : E)
    (hv : 2 * ‖ℓ‖ * (c : ℝ) * ‖v‖ < ℓ v) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ℓ (H.symm (H x + t • v) - x) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  · exact (inverse_ray_depth_pos H hH hc ℓ x v hv ht).le

end IdentityEstimate

section LocalExtension
variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- One-sided C¹ data with identity differential give an actual ambient
homeomorphism agreeing on a relative neighborhood, with arbitrarily small
global linearization error. The extension is only asserted continuous. -/
theorem exists_local_homeomorph_extension {f : E → E} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hdf : fderivWithin ℝ f s x = ContinuousLinearMap.id ℝ E)
    (c : ℝ≥0) (hc : 0 < c) (hc1 : c < 1) :
    ∃ U ∈ 𝓝[s] x, ∃ H : E ≃ₜ E, EqOn f H U ∧
      ApproximatesLinearOn H (ContinuousLinearMap.id ℝ E) univ c := by
  let k : ℝ≥0 := c / lipschitzExtensionConstant E
  have hk : 0 < k := div_pos hc (lipschitzExtensionConstant_pos E)
  have hck : lipschitzExtensionConstant E * k = c :=
    mul_div_cancel₀ c (ne_of_gt (lipschitzExtensionConstant_pos E))
  have hder : ∀ᶠ y in 𝓝[s] x,
      HasFDerivWithinAt (fun z => f z - z)
        (fderivWithin ℝ f s y - ContinuousLinearMap.id ℝ E) s y := by
    have hh := hf.eventually (by norm_num : (1 : WithTop ℕ∞) ≠ ∞)
    rw [insert_eq_of_mem hx] at hh
    filter_upwards [hh] with y hy
    exact (hy.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.sub
      (hasFDerivAt_id y).hasFDerivWithinAt
  have hcont : ContinuousWithinAt
      (fun y => fderivWithin ℝ f s y - ContinuousLinearMap.id ℝ E) s x :=
    (hf.continuousWithinAt_fderivWithin hu one_ne_zero hx).sub continuousWithinAt_const
  obtain ⟨U,hU,hLip⟩ := hs.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
    hder hcont k (by simpa only [hdf,sub_self,nnnorm_zero] using hk)
  have happ : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) U k :=
    hLip.approximatesLinearOn
  obtain ⟨H,hH,happH⟩ := exists_homeomorph_extension_with_error
    (ContinuousLinearEquiv.refl ℝ E) happ (Or.inr (by
      change lipschitzExtensionConstant E * k < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      simpa only [hck,ContinuousLinearMap.nnnorm_id,inv_one] using hc1))
  exact ⟨U,hU,H,hH,by simpa only [hck,ContinuousLinearEquiv.coe_refl] using happH⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- A convenient choice of error small enough for a given strict inward
direction. Its size is derived from the depth margin. -/
theorem exists_inward_error (ℓ : E →L[ℝ] ℝ) {v : E} (hv : 0 < ℓ v) :
    ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ) ≤ 1/2 ∧
      2 * ‖ℓ‖ * (c : ℝ) * ‖v‖ < ℓ v := by
  let a : ℝ := min (1/4) (ℓ v / (4*(‖ℓ‖*‖v‖+1)))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hv (by positivity))
  refine ⟨⟨a,ha.le⟩,ha,?_,?_⟩
  · exact (min_le_left _ _).trans (by norm_num)
  · have hab := min_le_right (1/4:ℝ) (ℓ v / (4*(‖ℓ‖*‖v‖+1)))
    have hmul : a * (4*(‖ℓ‖*‖v‖+1)) ≤ ℓ v :=
      (le_div_iff₀ (by positivity)).mp hab
    change 2 * ‖ℓ‖ * a * ‖v‖ < ℓ v
    nlinarith [mul_nonneg (norm_nonneg ℓ) (norm_nonneg v)]

/-- One actual inverse works for nearby boundary points and an open cone
of inward directions, not only for a single fixed normal ray. -/
theorem exists_local_inward_cone_inverse {f : E → E} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hdf : fderivWithin ℝ f s x = ContinuousLinearMap.id ℝ E)
    (ℓ : E →L[ℝ] ℝ) (hside : ∀ y, 0 ≤ ℓ (y-x) → y∈s)
    (v : E) (hv : 0 < ℓ v) :
    ∃ (H : E ≃ₜ E) (r : ℝ) (c : ℝ≥0), 0 < r ∧ 0 < c ∧
      (c : ℝ) ≤ 1/2 ∧ 2 * ‖ℓ‖ * (c : ℝ) * ‖v‖ < ℓ v ∧
      EqOn f H (ball x r ∩ s) ∧
      ∀ y ∈ ball x r, ℓ (y-x)=0 → ∀ w : E,
        2 * ‖ℓ‖ * (c : ℝ) * ‖w‖ < ℓ w → ∀ t : ℝ, 0 ≤ t →
        2 * t * ‖w‖ ≤ r →
        H.symm (f y+t • w) ∈ s ∧ f (H.symm (f y+t • w))=f y+t • w ∧
          (0<t → 0<ℓ (H.symm (f y+t • w)-x)) := by
  obtain ⟨c,hc,hchalf,hcv⟩ := exists_inward_error ℓ hv
  have hc1 : c < 1 := by exact_mod_cast (lt_of_le_of_lt hchalf (by norm_num : (1/2:ℝ)<1))
  obtain ⟨U,hU,H,hagree,happ⟩ := exists_local_homeomorph_extension hf hs hu hx hdf c hc hc1
  obtain ⟨a,ha,hball⟩ := mem_nhdsWithin_iff.mp hU
  have hrad : a/3 < a := by linarith
  refine ⟨H,a/3,c,by positivity,hc,hchalf,hcv,?_,?_⟩
  · exact hagree.mono (fun z hz => hball ⟨ball_subset_ball hrad.le hz.1,hz.2⟩)
  · intro y hy hydepth w hw t ht hsize
    have hys : y∈s := hside y hydepth.ge
    have hyU : y∈U := hball ⟨ball_subset_ball hrad.le hy,hys⟩
    have hHy : H y=f y := (hagree hyU).symm
    let z := H.symm (f y+t • w)
    have hsplit : ℓ (z-x)=ℓ (z-y)+ℓ (y-x) := by
      rw [←map_add]
      congr 1
      abel
    have hzdepth : 0≤ℓ (z-x) := by
      rw [hsplit,hydepth,add_zero]
      dsimp only [z]
      rw [←hHy]
      exact inverse_ray_depth_nonneg H happ hchalf ℓ y w hw ht
    have hzs := hside z hzdepth
    have hnorm : ‖z-y‖ ≤ 2*t*‖w‖ := by
      dsimp only [z]
      rw [←hHy]
      exact inverse_ray_norm_bound H happ hchalf y w ht
    have hzball : z∈ball x a := by
      change dist z x<a
      have hzy : dist z y ≤ a/3 := by rw [dist_eq_norm]; exact hnorm.trans hsize
      have hyx : dist y x<a/3 := hy
      calc
        dist z x ≤ dist z y+dist y x := dist_triangle _ _ _
        _ < a/3+a/3 := add_lt_add_of_le_of_lt hzy hyx
        _ < a := by linarith
    refine ⟨hzs,(hagree (hball ⟨hzball,hzs⟩)).trans (H.apply_symm_apply _),?_⟩
    intro htpos
    change 0<ℓ (z-x)
    rw [hsplit,hydepth,add_zero]
    dsimp only [z]
    rw [←hHy]
    exact inverse_ray_depth_pos H happ hchalf ℓ y w hw htpos

/-- Actual inward-ray lifting on any source containing the positive depth
half-space. The source condition is geometric; no inverse or collar is an input. -/
theorem exists_local_inward_ray_lift {f : E → E} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hdf : fderivWithin ℝ f s x = ContinuousLinearMap.id ℝ E)
    (ℓ : E →L[ℝ] ℝ) (hside : ∀ y, 0 ≤ ℓ (y-x) → y∈s)
    (v : E) (hv : 0 < ℓ v) :
    ∃ (H : E ≃ₜ E) (ε : ℝ), 0 < ε ∧ H x = f x ∧
      (∀ t ∈ Icc 0 ε, H.symm (f x + t • v) ∈ s ∧
        f (H.symm (f x + t • v)) = f x + t • v) ∧
      (∀ t ∈ Ioc 0 ε, 0 < ℓ (H.symm (f x + t • v)-x)) := by
  obtain ⟨c,hc,hchalf,hcv⟩ := exists_inward_error ℓ hv
  have hc1 : c < 1 := by exact_mod_cast (lt_of_le_of_lt hchalf (by norm_num : (1/2:ℝ)<1))
  obtain ⟨U,hU,H,hagree,happ⟩ := exists_local_homeomorph_extension hf hs hu hx hdf c hc hc1
  have hxU : x ∈ U := mem_of_mem_nhdsWithin hx hU
  have hHx : H x = f x := (hagree hxU).symm
  obtain ⟨a,ha,hball⟩ := mem_nhdsWithin_iff.mp hU
  have htraj : ContinuousAt (fun t : ℝ => H.symm (f x + t • v)) 0 :=
    H.symm.continuous.continuousAt.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hzero : H.symm (f x + (0:ℝ) • v) = x := by simp [←hHx]
  have htend : ∀ᶠ t : ℝ in 𝓝 0, H.symm (f x + t • v) ∈ ball x a := by
    apply htraj.eventually
    change ball x a ∈ 𝓝 (H.symm (f x + (0:ℝ) • v))
    rw [hzero]
    exact ball_mem_nhds x ha
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp htend
  refine ⟨H,δ/2,half_pos hδ,hHx,?_,?_⟩
  · intro t ht
    have hdepth : 0 ≤ ℓ (H.symm (f x + t • v)-x) := by
      rw [←hHx]
      exact inverse_ray_depth_nonneg H happ hchalf ℓ x v hcv ht.1
    have hmem := hside _ hdepth
    have htball : t ∈ ball (0:ℝ) δ := by
      rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    have hinU : H.symm (f x + t • v) ∈ U := hball ⟨hδsub htball,hmem⟩
    exact ⟨hmem,(hagree hinU).trans (H.apply_symm_apply _)⟩
  · intro t ht
    rw [←hHx]
    exact inverse_ray_depth_pos H happ hchalf ℓ x v hcv ht.1

end LocalExtension

section ArbitraryDifferential
variable [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ F] in
/-- Physical-coordinate version: normalize by the actual invertible
differential, construct the inverse, and transform back. -/
theorem exists_local_inward_cone_inverse_of_derivative {f : E → F} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hx : x∈s)
    (A : E ≃L[ℝ] F) (hA : HasFDerivWithinAt f (A : E →L[ℝ] F) s x)
    (ℓ : E →L[ℝ] ℝ) (hside : ∀ y, 0≤ℓ (y-x) → y∈s)
    (v : F) (hv : 0<ℓ (A.symm v)) :
    ∃ (H : E ≃ₜ F) (r : ℝ) (c : ℝ≥0), 0<r ∧ 0<c ∧
      (c : ℝ)≤1/2 ∧ 2*‖ℓ‖*(c : ℝ)*‖A.symm v‖<ℓ (A.symm v) ∧
      EqOn f H (ball x r ∩ s) ∧
      ∀ y∈ball x r, ℓ (y-x)=0 → ∀ w : F,
        2*‖ℓ‖*(c : ℝ)*‖A.symm w‖<ℓ (A.symm w) → ∀ t : ℝ, 0≤t →
        2*t*‖A.symm w‖≤r →
        H.symm (f y+t • w)∈s ∧ f (H.symm (f y+t • w))=f y+t • w ∧
          (0<t → 0<ℓ (H.symm (f y+t • w)-x)) := by
  let g : E→E := fun z => A.symm (f z)
  have hg : ContDiffWithinAt ℝ 1 g s x :=
    A.symm.contDiff.contDiffAt.comp_contDiffWithinAt x hf
  have hdg : HasFDerivWithinAt g (ContinuousLinearMap.id ℝ E) s x := by
    have hh := A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x hA
    convert hh using 1
    · rfl
    · ext z
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨H,r,c,hr,hc,hchalf,hcv,hagree,hcone⟩ :=
    exists_local_inward_cone_inverse hg hs hu hx (hdg.fderivWithin (hu x hx))
      ℓ hside (A.symm v) hv
  let L : E ≃ₜ F := H.trans A.toHomeomorph
  have hinverse (y : E) (t : ℝ) (w : F) :
      L.symm (f y+t • w)=H.symm (g y+t • A.symm w) := by
    change H.symm (A.symm (f y+t • w))=H.symm (A.symm (f y)+t • A.symm w)
    rw [map_add,map_smul]
  refine ⟨L,r,c,hr,hc,hchalf,hcv,?_,?_⟩
  · intro y hy
    apply A.symm.injective
    change g y=A.symm (A (H y))
    rw [A.symm_apply_apply]
    exact hagree hy
  · intro y hy hydepth w hw t ht hsize
    obtain ⟨hmem,heq,hdepth⟩ := hcone y hy hydepth (A.symm w) hw t ht hsize
    rw [hinverse]
    refine ⟨hmem,?_,hdepth⟩
    apply A.symm.injective
    simpa only [g,map_add,map_smul] using heq

end ArbitraryDifferential

section HalfSpace
variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- An affine half-space with its genuine depth coordinate. -/
def halfSpace (ℓ : E →L[ℝ] ℝ) (x : E) : Set E := {y | 0≤ℓ (y-x)}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_halfSpace (ℓ : E →L[ℝ] ℝ) (x : E) : Convex ℝ (halfSpace ℓ x) := by
  convert
    ((convex_Ici (0:ℝ)).linear_preimage ℓ.toLinearMap).translate_preimage_left (-x)
    using 1
  ext y
  simp only [halfSpace,sub_eq_add_neg,mem_preimage,mem_Ici,mem_ofPred_eq,
    ContinuousLinearMap.coe_coe]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem uniqueDiffOn_halfSpace (ℓ : E →L[ℝ] ℝ) (x : E) {v : E} (hv : 0<ℓ v) :
    UniqueDiffOn ℝ (halfSpace ℓ x) := by
  apply uniqueDiffOn_convex (convex_halfSpace ℓ x)
  have hopen : IsOpen {y : E | 0<ℓ (y-x)} :=
    isOpen_lt continuous_const (ℓ.continuous.comp (continuous_id.sub continuous_const))
  have hsub : {y : E | 0<ℓ (y-x)} ⊆ halfSpace ℓ x := by
    intro y hy
    exact (show 0<ℓ (y-x) from hy).le
  refine ⟨x+v,interior_maximal hsub hopen ?_⟩
  simpa only [mem_ofPred_eq,add_sub_cancel_left] using hv

omit [FiniteDimensional ℝ F] in
/-- The local topological inverse for a literal half-space follows only
from one-sided C¹ regularity, the actual differential, and a strict inward
direction. Nearby basepoints and directions use the same actual inverse. -/
theorem exists_halfSpace_inward_inverse {f : E → F} (ℓ : E →L[ℝ] ℝ) (x : E)
    (hf : ContDiffWithinAt ℝ 1 f (halfSpace ℓ x) x)
    (A : E ≃L[ℝ] F)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] F) (halfSpace ℓ x) x)
    (v : F) (hv : 0<ℓ (A.symm v)) :
    ∃ (H : E ≃ₜ F) (r : ℝ) (c : ℝ≥0), 0<r ∧ 0<c ∧
      (c : ℝ)≤1/2 ∧ 2*‖ℓ‖*(c : ℝ)*‖A.symm v‖<ℓ (A.symm v) ∧
      EqOn f H (ball x r ∩ halfSpace ℓ x) ∧
      ∀ y∈ball x r, ℓ (y-x)=0 → ∀ w : F,
        2*‖ℓ‖*(c : ℝ)*‖A.symm w‖<ℓ (A.symm w) → ∀ t : ℝ, 0≤t →
        2*t*‖A.symm w‖≤r →
        H.symm (f y+t • w)∈halfSpace ℓ x ∧
          f (H.symm (f y+t • w))=f y+t • w ∧
          (0<t → 0<ℓ (H.symm (f y+t • w)-x)) :=
  exists_local_inward_cone_inverse_of_derivative hf (convex_halfSpace ℓ x)
    (uniqueDiffOn_halfSpace ℓ x hv) (by simp [halfSpace]) A hA ℓ
      (fun _ hy => hy) v hv

end HalfSpace
end ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_homeomorph_extension_with_error,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_norm_bound,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_depth_pos,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_depth_nonneg,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_homeomorph_extension,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_inward_error,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_cone_inverse,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_ray_lift,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_cone_inverse_of_derivative,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.uniqueDiffOn_halfSpace,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_halfSpace_inward_inverse] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
