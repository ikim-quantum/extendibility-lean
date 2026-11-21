import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import ExtendibilityPaper.Geometry.CompactLevelNormalCoordinates
import ExtendibilityPaper.Geometry.NearestPointDerivative

/-!
# Smooth inverse of actual normalized-gradient normal coordinates

The augmented ambient map records both a normal displacement and the scalar
level. Its derivative is invertible at sufficiently short normal displacements.
The inverse function theorem therefore supplies a genuine smooth inverse; no
smooth tubular parametrization or smooth nearest-point map is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the actual unit normal is perpendicular to that normal. -/
theorem inner_normal_fderiv_normal {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x : E}
    (hx : 0 < ‖fderiv ℝ f x‖) (v : E) :
    ⟪normal f x, fderiv ℝ (normal f) x v⟫_ℝ = 0 := by
  have hn := ((contDiffAt_normal hf hx).differentiableAt (by simp)).hasFDerivAt
  have he : (fun z => ‖normal f z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hpos : ∀ᶠ z in 𝓝 x, 0 < ‖fderiv ℝ f z‖ :=
      (isOpen_lt continuous_const (hf.continuous_fderiv (by simp)).norm).mem_nhds hx
    filter_upwards [hpos] with z hz
    rw [norm_normal f hz]
    norm_num
  have hd := hn.norm_sq.congr_of_eventuallyEq he.symm
  have hzero := hd.fderiv
  simp only [fderiv_const_apply] at hzero
  have hv := congrArg (fun D : E →L[ℝ] ℝ => D v) hzero
  simp only [zero_apply, two_smul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hv
  linarith

/-- Ambient normal displacement, augmented by the scalar level coordinate. -/
def normalAugmented (f : E → ℝ) (a : ℝ) (p : E × ℝ) : E × ℝ :=
  (p.1 + p.2 • normal f p.1, f p.1 - a)

/-- The actual differential of the augmented map. -/
def normalAugmentedDerivative (f : E → ℝ) (x : E) (t : ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.fst ℝ E ℝ +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (normal f x)) +
      t • (fderiv ℝ (normal f) x).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
    ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E ℝ))

@[simp] theorem normalAugmentedDerivative_apply (f : E → ℝ) (x : E) (t : ℝ)
    (p : E × ℝ) :
    normalAugmentedDerivative f x t p =
      (p.1 + p.2 • normal f x + t • fderiv ℝ (normal f) x p.1,
        fderiv ℝ f x p.1) := rfl

theorem hasFDerivAt_normalAugmented {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) {x : E} (hx : 0 < ‖fderiv ℝ f x‖) (t : ℝ) :
    HasFDerivAt (normalAugmented f a) (normalAugmentedDerivative f x t) (x,t) := by
  have hn := ((contDiffAt_normal hf hx).differentiableAt (by simp)).hasFDerivAt
  have hh := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t))).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t))).smul
      (hn.comp (x,t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t)))))).prodMk
    ((((hf.differentiable (by simp) x).hasFDerivAt).comp (x,t)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t)))).sub_const a)
  convert hh using 1
  · rfl
  · ext p <;> simp [normalAugmentedDerivative, add_assoc]

theorem contDiffAt_normalAugmented {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) {x : E} (hx : 0 < ‖fderiv ℝ f x‖) (t : ℝ) :
    ContDiffAt ℝ ∞ (normalAugmented f a) (x,t) := by
  exact (contDiffAt_fst.add (contDiffAt_snd.smul
    ((contDiffAt_normal hf hx).comp (x,t) contDiffAt_fst))).prodMk
    ((hf.contDiffAt.comp (x,t) contDiffAt_fst).sub contDiffAt_const)

/-- Orthogonality and the strict derivative bound rule out every kernel vector. -/
theorem normalAugmentedDerivative_injective {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : 0 < ‖fderiv ℝ f x‖) {t : ℝ}
    (ht : |t| * ‖fderiv ℝ (normal f) x‖ < 1) :
    Function.Injective (normalAugmentedDerivative f x t) := by
  apply (normalAugmentedDerivative f x t).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hfirst := congrArg Prod.fst hp
  have hsecond := congrArg Prod.snd hp
  change p.1 + p.2 • normal f x + t • fderiv ℝ (normal f) x p.1 = 0 at hfirst
  change fderiv ℝ f x p.1 = 0 at hsecond
  have hinner := congrArg (fun v : E => ⟪normal f x,v⟫_ℝ) hfirst
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    normal_orthogonal f x hsecond, inner_normal_fderiv_normal hf hx,
    real_inner_self_eq_norm_sq, norm_normal f hx] at hinner
  have hs : p.2 = 0 := by simpa using hinner
  rw [hs,zero_smul,add_zero] at hfirst
  have hnorm : ‖p.1‖ ≤ (|t| * ‖fderiv ℝ (normal f) x‖) * ‖p.1‖ := by
    calc
      ‖p.1‖ = ‖t • fderiv ℝ (normal f) x p.1‖ := by
        calc
          ‖p.1‖ = ‖-(t • fderiv ℝ (normal f) x p.1)‖ :=
            congrArg norm (eq_neg_of_add_eq_zero_left hfirst)
          _ = _ := norm_neg _
      _ = |t| * ‖fderiv ℝ (normal f) x p.1‖ := norm_smul _ _
      _ ≤ |t| * (‖fderiv ℝ (normal f) x‖ * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (normal f) x).le_opNorm p.1) (abs_nonneg _)
      _ = _ := by ring
  have hp0 : p.1 = 0 := by
    by_contra hh
    have hn := norm_pos_iff.mpr hh
    have := mul_lt_mul_of_pos_right ht hn
    nlinarith
  exact Prod.ext hp0 hs

variable [FiniteDimensional ℝ E]

/-- The derivative is an isomorphism of the actual ambient product spaces. -/
def normalAugmentedDerivativeEquiv {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : 0 < ‖fderiv ℝ f x‖) {t : ℝ}
    (ht : |t| * ‖fderiv ℝ (normal f) x‖ < 1) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (LinearEquiv.ofInjectiveEndo (normalAugmentedDerivative f x t).toLinearMap
    (normalAugmentedDerivative_injective hf hx ht)).toContinuousLinearEquiv

/-- The inverse function theorem supplies a genuine local smooth normal inverse. -/
theorem exists_smooth_normalAugmented_inverse {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) {x : E} (hx : 0 < ‖fderiv ℝ f x‖) {t : ℝ}
    (ht : |t| * ‖fderiv ℝ (normal f) x‖ < 1) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      (x,t) ∈ e.source ∧ (e : E × ℝ → E × ℝ) = normalAugmented f a ∧
      ContDiffAt ℝ ∞ e.symm (normalAugmented f a (x,t)) := by
  let A := normalAugmentedDerivativeEquiv hf hx ht
  have hA : HasFDerivAt (normalAugmented f a) (A : (E × ℝ) →L[ℝ] (E × ℝ)) (x,t) :=
    hasFDerivAt_normalAugmented hf a hx t
  have hG := contDiffAt_normalAugmented hf a hx t
  let e := hG.toOpenPartialHomeomorph (normalAugmented f a) hA (by simp)
  refine ⟨e,hG.mem_toOpenPartialHomeomorph_source hA (by simp),rfl,?_⟩
  exact hG.to_localInverse hA (by simp)

/-- Canonical signed nearest-point coordinates, totalized only to state ambient
smoothness. On the tube these are exactly the inverse of the normal collar. -/
def nearestNormalCoordinates {f : E → ℝ} {a : ℝ}
    (hK : IsCompact {x | f x = a}) (r : ℝ) (z : E) : E × ℝ :=
  let p := NearestPoint.extension hK r z
  (p, ⟪normal f p,z-p⟫_ℝ)

omit [FiniteDimensional ℝ E] in
theorem nearestNormalCoordinates_spec {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖) {z : E}
    (hz : z ∈ thickening r {x | f x = a}) :
    f (nearestNormalCoordinates hK r z).1 = a ∧
      |(nearestNormalCoordinates hK r z).2| < r ∧
      normalAugmented f a (nearestNormalCoordinates hK r z) = (z,0) := by
  have hs := nearest_signed_coordinate_spec hf hK hreg ⟨z,hz⟩
  dsimp only [nearestNormalCoordinates]
  rw [NearestPoint.extension_of_mem hK hz]
  refine ⟨(NearestPoint.map hK r ⟨z,hz⟩).property,hs.2,?_⟩
  apply Prod.ext
  · exact hs.1.symm
  · change f (NearestPoint.map hK r ⟨z,hz⟩).val - a = 0
    rw [(NearestPoint.map hK r ⟨z,hz⟩).property,sub_self]

omit [FiniteDimensional ℝ E] in
theorem continuousOn_nearestNormalCoordinates {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) :
    ContinuousOn (nearestNormalCoordinates hK r) (thickening r {x | f x = a}) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hp := NearestPoint.continuous_map hK r (level_nearest_unique hf hreg hinj)
  have hn : Continuous (fun x : {z : E | f z = a} => normal f x.val) :=
    (contDiffOn_normal hf hreg).continuousOn.domRestrict
  have hh := (continuous_subtype_val.comp hp).prodMk
    ((hn.comp hp).inner (𝕜 := ℝ)
      (continuous_subtype_val.sub (continuous_subtype_val.comp hp)))
  convert hh using 1
  funext z
  change nearestNormalCoordinates hK r z.val = _
  simp only [nearestNormalCoordinates, NearestPoint.extension_of_mem hK z.property]
  rfl

/-- The continuous nearest coordinates agree locally with the actual smooth
inverse furnished by the inverse function theorem. -/
theorem contDiffAt_nearestNormalCoordinates {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) {z : E}
    (hz : z ∈ thickening r {x | f x = a})
    (hsmall : |(nearestNormalCoordinates hK r z).2| *
      ‖fderiv ℝ (normal f) (nearestNormalCoordinates hK r z).1‖ < 1) :
    ContDiffAt ℝ ∞ (nearestNormalCoordinates hK r) z := by
  let C := nearestNormalCoordinates hK r
  have hs := nearestNormalCoordinates_spec hf hK hreg hz
  obtain ⟨e,he,heq,hci⟩ := exists_smooth_normalAugmented_inverse hf a
    (hreg (C z).1 hs.1) hsmall
  have hcz : normalAugmented f a ((C z).1,(C z).2) = (z,0) := hs.2.2
  rw [hcz] at hci
  have hC : ContinuousAt C z :=
    (continuousOn_nearestNormalCoordinates hf hK hreg hinj z hz).continuousAt
      (isOpen_thickening.mem_nhds hz)
  have hnear : ∀ᶠ y in 𝓝 z, C y ∈ e.source :=
    hC.eventually (e.open_source.mem_nhds he)
  have hevent : (fun y : E => e.symm (y,0)) =ᶠ[𝓝 z] C := by
    filter_upwards [hnear,isOpen_thickening.mem_nhds hz] with y hy hytube
    have hyG := (nearestNormalCoordinates_spec hf hK hreg hytube).2.2
    have hyinv := e.left_inv hy
    rw [heq,hyG] at hyinv
    exact hyinv
  have hlocal : ContDiffAt ℝ ∞ (fun y : E => e.symm (y,0)) z :=
    hci.comp z (contDiffAt_id.prodMk contDiffAt_const)
  exact hlocal.congr_of_eventuallyEq hevent.symm

/-- A uniform normal derivative bound gives smooth nearest coordinates on the
entire open normal tube, including its central level. -/
theorem contDiffOn_nearestNormalCoordinates {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r))
    (hbound : ∀ x, f x = a → r * ‖fderiv ℝ (normal f) x‖ ≤ 1) :
    ContDiffOn ℝ ∞ (nearestNormalCoordinates hK r) (thickening r {x | f x = a}) := by
  intro z hz
  apply (contDiffAt_nearestNormalCoordinates hf hK hreg hinj hz ?_).contDiffWithinAt
  have hs := nearestNormalCoordinates_spec hf hK hreg hz
  by_cases hn : ‖fderiv ℝ (normal f) (nearestNormalCoordinates hK r z).1‖ = 0
  · rw [hn,mul_zero]
    norm_num
  · exact (mul_lt_mul_of_pos_right hs.2.1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).trans_le
      (hbound _ hs.1)

/-- In particular, the canonical nearest-point projection is genuinely smooth,
not merely continuous or chosen as an abstract inverse. -/
theorem contDiffOn_nearestPoint_of_normal_derivative_bound {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r))
    (hbound : ∀ x, f x = a → r * ‖fderiv ℝ (normal f) x‖ ≤ 1) :
    ContDiffOn ℝ ∞ (NearestPoint.extension hK r) (thickening r {x | f x = a}) :=
  (contDiffOn_nearestNormalCoordinates hf hK hreg hinj hbound).fst

omit [FiniteDimensional ℝ E] in
/-- These ambient coordinate functions are exactly the already constructed
normal homeomorphism's inverse, after forgetting the subtype bounds. -/
theorem nearestNormalCoordinates_eq_homeomorph_symm {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) (z : thickening r {x | f x = a}) :
    nearestNormalCoordinates hK r z.val =
      (((compactLevelNormalHomeomorph hf hK hreg hinj).symm z).1.val,
        ((compactLevelNormalHomeomorph hf hK hreg hinj).symm z).2.val) := by
  simp only [nearestNormalCoordinates,NearestPoint.extension_of_mem hK z.property,
    compactLevelNormalHomeomorph_symm_apply]

section IntoLevel

variable {d : ℕ} {f : Ambient d → ℝ} {a : ℝ}
variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E₀ H}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Ambient smoothness lifts into the actual constructed regular-level atlas. -/
theorem contMDiffWithinAt_level_of_coe (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    {g : X → {z : Ambient d | f z = a}} {s : Set X} {x : X}
    (hg : ContMDiffWithinAt J (𝓡 d) ∞ (fun z => (g z).val) s x) :
    letI := levelChartedSpace hf hreg
    ContMDiffWithinAt J (𝓡 (d-1)) ∞ g s x := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  have hcont : ContinuousWithinAt g s x :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hg.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont,?_⟩
  have hlocal := (levelChartData hf hreg (g x)).forward_smooth.contDiffAt.comp_contMDiffWithinAt
    (f := fun z : X => (g z).val) (x := x) hg
  apply hlocal.congr_of_eventuallyEq
  · exact Filter.Eventually.of_forall (fun z => (levelChartData hf hreg (g x)).chart_eq (g z))
  · exact (levelChartData hf hreg (g x)).chart_eq (g x)

end IntoLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``inner_normal_fderiv_normal, ``normalAugmented,
      ``normalAugmentedDerivative, ``normalAugmentedDerivative_apply,
      ``hasFDerivAt_normalAugmented, ``contDiffAt_normalAugmented,
      ``normalAugmentedDerivative_injective, ``normalAugmentedDerivativeEquiv,
      ``exists_smooth_normalAugmented_inverse, ``nearestNormalCoordinates,
      ``nearestNormalCoordinates_spec, ``continuousOn_nearestNormalCoordinates,
      ``contDiffAt_nearestNormalCoordinates, ``contDiffOn_nearestNormalCoordinates,
      ``contDiffOn_nearestPoint_of_normal_derivative_bound,
      ``nearestNormalCoordinates_eq_homeomorph_symm, ``contMDiffWithinAt_level_of_coe] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothLevel
