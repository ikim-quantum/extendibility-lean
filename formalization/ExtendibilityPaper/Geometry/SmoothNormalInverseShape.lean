import ExtendibilityPaper.Geometry.SmoothNormalInverse

/-!
# Smooth normal inverse from the actual tangential shape bound

Only tangent directions occur in the kernel of the augmented derivative:
its scalar component first forces the tangent condition. Thus the intrinsic
shape estimate suffices for invertibility, without any bound on the ambient
normal-direction derivative. The resulting local inverse is identified with
the canonical nearest-point coordinates by their already proved continuity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The tangent shape bound alone eliminates every augmented kernel vector. -/
theorem normalAugmentedDerivative_injective_of_shape {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : E} (hx : 0 < ‖fderiv ℝ f x‖) {r t : ℝ}
    (ht : |t| < r)
    (hshape : ∀ v, fderiv ℝ f x v = 0 →
      r * ‖fderiv ℝ (normal f) x v‖ ≤ ‖v‖) :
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
  have hn : ‖p.1‖ = |t| * ‖fderiv ℝ (normal f) x p.1‖ := by
    calc
      ‖p.1‖ = ‖-(t • fderiv ℝ (normal f) x p.1)‖ :=
        congrArg norm (eq_neg_of_add_eq_zero_left hfirst)
      _ = ‖t • fderiv ℝ (normal f) x p.1‖ := norm_neg _
      _ = _ := norm_smul _ _
  have hineq : r * ‖p.1‖ ≤ |t| * ‖p.1‖ := by
    calc
      r * ‖p.1‖ = |t| * (r * ‖fderiv ℝ (normal f) x p.1‖) := by
        rw [hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hshape p.1 hsecond) (abs_nonneg t)
  have hp0 : p.1 = 0 := by
    by_contra hh
    exact (not_lt_of_ge hineq) (mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hh))
  exact Prod.ext hp0 hs

variable [FiniteDimensional ℝ E]

/-- The actual augmented derivative is an ambient linear equivalence from the
tangential bound, with no assumed normal-coordinate diffeomorphism. -/
def normalAugmentedDerivativeEquivOfShape {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : 0 < ‖fderiv ℝ f x‖) {r t : ℝ} (ht : |t| < r)
    (hshape : ∀ v, fderiv ℝ f x v = 0 →
      r * ‖fderiv ℝ (normal f) x v‖ ≤ ‖v‖) :
    (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (LinearEquiv.ofInjectiveEndo (normalAugmentedDerivative f x t).toLinearMap
    (normalAugmentedDerivative_injective_of_shape hf hx ht hshape)).toContinuousLinearEquiv

/-- The genuine local smooth inverse follows from the inverse function theorem. -/
theorem exists_smooth_normalAugmented_inverse_of_shape {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ) {x : E} (hx : 0 < ‖fderiv ℝ f x‖)
    {r t : ℝ} (ht : |t| < r)
    (hshape : ∀ v, fderiv ℝ f x v = 0 →
      r * ‖fderiv ℝ (normal f) x v‖ ≤ ‖v‖) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      (x,t) ∈ e.source ∧ (e : E × ℝ → E × ℝ) = normalAugmented f a ∧
      ContDiffAt ℝ ∞ e.symm (normalAugmented f a (x,t)) := by
  let A := normalAugmentedDerivativeEquivOfShape hf hx ht hshape
  have hA : HasFDerivAt (normalAugmented f a) (A : (E × ℝ) →L[ℝ] (E × ℝ)) (x,t) :=
    hasFDerivAt_normalAugmented hf a hx t
  have hG := contDiffAt_normalAugmented hf a hx t
  let e := hG.toOpenPartialHomeomorph (normalAugmented f a) hA (by simp)
  refine ⟨e,hG.mem_toOpenPartialHomeomorph_source hA (by simp),rfl,?_⟩
  exact hG.to_localInverse hA (by simp)

/-- At each point of the metric tube, the canonical inverse agrees with the
local smooth inverse obtained using only the shape bound at its nearest point. -/
theorem contDiffAt_nearestNormalCoordinates_of_shape {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) {z : E}
    (hz : z ∈ thickening r {x | f x = a})
    (hshape : ∀ v, fderiv ℝ f (nearestNormalCoordinates hK r z).1 v = 0 →
      r * ‖fderiv ℝ (normal f) (nearestNormalCoordinates hK r z).1 v‖ ≤ ‖v‖) :
    ContDiffAt ℝ ∞ (nearestNormalCoordinates hK r) z := by
  let C := nearestNormalCoordinates hK r
  have hs := nearestNormalCoordinates_spec hf hK hreg hz
  obtain ⟨e,he,heq,hci⟩ := exists_smooth_normalAugmented_inverse_of_shape hf a
    (hreg (C z).1 hs.1) hs.2.1 hshape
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

/-- The actual nearest-point and signed-height coordinates are smooth on the
whole tube from its tangential shape estimate alone. -/
theorem contDiffOn_nearestNormalCoordinates_of_shape {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r))
    (hshape : ∀ x, f x = a → ∀ v, fderiv ℝ f x v = 0 →
      r * ‖fderiv ℝ (normal f) x v‖ ≤ ‖v‖) :
    ContDiffOn ℝ ∞ (nearestNormalCoordinates hK r) (thickening r {x | f x = a}) := by
  intro z hz
  exact (contDiffAt_nearestNormalCoordinates_of_shape hf hK hreg hinj hz
    (hshape _ (nearestNormalCoordinates_spec hf hK hreg hz).1)).contDiffWithinAt

/-- In particular the genuine nearest-point projection is smooth under the
intrinsic shape bound; ambient normal-direction control is not required. -/
theorem contDiffOn_nearestPoint_of_shape {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r))
    (hshape : ∀ x, f x = a → ∀ v, fderiv ℝ f x v = 0 →
      r * ‖fderiv ℝ (normal f) x v‖ ≤ ‖v‖) :
    ContDiffOn ℝ ∞ (NearestPoint.extension hK r) (thickening r {x | f x = a}) :=
  (contDiffOn_nearestNormalCoordinates_of_shape hf hK hreg hinj hshape).fst

open Lean Elab Command in
run_cmd do
  for decl in #[``normalAugmentedDerivative_injective_of_shape,
      ``normalAugmentedDerivativeEquivOfShape,
      ``exists_smooth_normalAugmented_inverse_of_shape,
      ``contDiffAt_nearestNormalCoordinates_of_shape,
      ``contDiffOn_nearestNormalCoordinates_of_shape, ``contDiffOn_nearestPoint_of_shape] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothLevel
