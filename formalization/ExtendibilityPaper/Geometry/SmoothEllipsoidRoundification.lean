import ExtendibilityPaper.Geometry.SmoothStarRoundification
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Exact supported roundification of an actual affine ellipsoid

The defining quadratic form proves radial transversality directly. The
resulting actual smooth isotopy sends both the closed and open ellipsoid
to exactly round balls. One exterior support radius is fixed before the
desired terminal radius is specified.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def definingFunction (L : E ≃L[ℝ] E) (r : ℝ) (x : E) : ℝ := ‖L.symm x‖^2-r^2

theorem contDiff_definingFunction (L : E ≃L[ℝ] E) (r : ℝ) :
    ContDiff ℝ ∞ (definingFunction L r) :=
  (L.symm.contDiff.norm_sq ℝ).sub contDiff_const

theorem fderiv_definingFunction_radial (L : E ≃L[ℝ] E) (r : ℝ) (x : E) :
    fderiv ℝ (definingFunction L r) x x=2*‖L.symm x‖^2 := by
  have hd := ((L.symm.hasFDerivAt (x := x)).norm_sq.sub_const (r^2)).fderiv
  change fderiv ℝ (definingFunction L r) x=_ at hd
  rw [hd]
  simp only [two_smul,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,innerSL_apply_apply,real_inner_self_eq_norm_sq,two_mul]

theorem closedSublevel (L : E ≃L[ℝ] E) {r : ℝ} (hr : 0<r) :
    {x | definingFunction L r x≤0}=L '' closedBall (0:E) r := by
  ext x
  constructor
  · intro hx
    refine ⟨L.symm x,?_,L.apply_symm_apply x⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖L.symm x‖^2-r^2≤0 at hx
    nlinarith [norm_nonneg (L.symm x)]
  · rintro ⟨y,hy,rfl⟩
    have hy' : ‖y‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hy
    change ‖L.symm (L y)‖^2-r^2≤0
    rw [L.symm_apply_apply]
    nlinarith [norm_nonneg y]

theorem openSublevel (L : E ≃L[ℝ] E) {r : ℝ} (hr : 0<r) :
    {x | definingFunction L r x<0}=L '' ball (0:E) r := by
  ext x
  constructor
  · intro hx
    refine ⟨L.symm x,?_,L.apply_symm_apply x⟩
    rw [mem_ball,dist_zero_right]
    change ‖L.symm x‖^2-r^2<0 at hx
    nlinarith [norm_nonneg (L.symm x)]
  · rintro ⟨y,hy,rfl⟩
    have hy' : ‖y‖<r := by simpa only [mem_ball,dist_zero_right] using hy
    change ‖L.symm (L y)‖^2-r^2<0
    rw [L.symm_apply_apply]
    nlinarith [norm_nonneg y]

theorem radial_pos_on_level (L : E ≃L[ℝ] E) {r : ℝ} (hr : 0<r)
    {x : E} (hx : definingFunction L r x=0) :
    0<fderiv ℝ (definingFunction L r) x x := by
  rw [fderiv_definingFunction_radial]
  change ‖L.symm x‖^2-r^2=0 at hx
  nlinarith [sq_pos_of_pos hr]

/-- Translation, with the literal affine formula and smooth inverse. -/
def translation (c : E) : E ≃ₘ[ℝ] E where
  toFun x := c+x
  invFun x := x-c
  left_inv x := by change (c+x)-c=x; simp only [add_sub_cancel_left]
  right_inv x := by change c+(x-c)=x; simp only [add_sub_cancel]
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

@[simp] theorem translation_apply (c x : E) : translation c x=c+x := rfl
@[simp] theorem translation_symm_apply (c x : E) : (translation c).symm x=x-c := rfl

theorem translation_image_closedBall (c : E) (r : ℝ) :
    translation c '' closedBall (0:E) r=closedBall c r := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [translation_apply,mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hx
  · intro hy
    refine ⟨y-c,?_,?_⟩
    · simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hy
    · simp only [translation_apply,add_sub_cancel]

theorem translation_image_ball (c : E) (r : ℝ) :
    translation c '' ball (0:E) r=ball c r := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [translation_apply,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hx
  · intro hy
    refine ⟨y-c,?_,?_⟩
    · simpa only [mem_ball,dist_eq_norm,sub_zero] using hy
    · simp only [translation_apply,add_sub_cancel]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- One fixed exterior ball works for all desired terminal sizes and all
real times. The final images are exactly round, for closed and open sets. -/
theorem exists_arbitrarily_small_round_isotopy (L : E ≃L[ℝ] E) (c : E)
    {r : ℝ} (hr : 0<r) :
    ∃ B : ℝ, 0<B ∧ ∀ ε : ℝ, 0<ε →
      ∃ s : ℝ, 0<s ∧ s<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' ((fun x => c+L x) '' closedBall (0:E) r)=closedBall c s ∧
        H 1 '' ((fun x => c+L x) '' ball (0:E) r)=ball c s ∧
        (∀ u x, x∉ball c B → H u x=x) := by
  have hf := contDiff_definingFunction L r
  have hcompact : IsCompact {x | definingFunction L r x≤0} := by
    rw [closedSublevel L hr]
    exact (isCompact_closedBall (0:E) r).image L.continuous
  have hzero : definingFunction L r 0<0 := by
    simp only [definingFunction,map_zero,norm_zero,zero_pow (by norm_num : 2≠0),zero_sub]
    exact neg_neg_of_pos (sq_pos_of_pos hr)
  obtain ⟨B,hB,hround⟩ := SmoothStarRadial.exists_arbitrarily_small_round_isotopy
    hf hcompact hzero (fun _ hx => radial_pos_on_level L hr hx)
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨s,hs,hsε,H,hH,hHi,hH0,hHclosed,hHopen,hHfix⟩ := hround ε hε
  let G : ℝ→E ≃ₘ[ℝ] E := fun u => ((translation c).symm.trans (H u)).trans (translation c)
  have hG (u : ℝ) (x : E) : G u x=c+H u (x-c) := rfl
  refine ⟨s,hs,hsε,G,?_,?_,?_,?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ×E => c+H p.1 (p.2-c))
    exact contDiff_const.add (hH.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))
  · change ContDiff ℝ ∞ (fun p : ℝ×E => c+(H p.1).symm (p.2-c))
    exact contDiff_const.add (hHi.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))
  · intro x
    rw [hG,hH0]
    abel
  · rw [closedSublevel L hr] at hHclosed
    rw [image_image]
    have he : (fun x => G 1 (c+L x))=(fun x => translation c (H 1 (L x))) := by
      funext x
      rw [hG,add_sub_cancel_left,translation_apply]
    rw [he]
    calc
      _=translation c '' ((H 1) '' (L '' closedBall (0:E) r)) := by simp only [image_image]
      _=closedBall c s := by rw [hHclosed,translation_image_closedBall]
  · rw [openSublevel L hr] at hHopen
    rw [image_image]
    have he : (fun x => G 1 (c+L x))=(fun x => translation c (H 1 (L x))) := by
      funext x
      rw [hG,add_sub_cancel_left,translation_apply]
    rw [he]
    calc
      _=translation c '' ((H 1) '' (L '' ball (0:E) r)) := by simp only [image_image]
      _=ball c s := by rw [hHopen,translation_image_ball]
  · intro u x hx
    have hx0 : x-c∉ball (0:E) B := by
      simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
    rw [hG,hHfix u (x-c) hx0]
    abel

end ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.contDiff_definingFunction,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.fderiv_definingFunction_radial,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.closedSublevel,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.openSublevel,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.radial_pos_on_level,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.translation,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.translation_apply,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.translation_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.translation_image_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.translation_image_ball,
      ``ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification.exists_arbitrarily_small_round_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
