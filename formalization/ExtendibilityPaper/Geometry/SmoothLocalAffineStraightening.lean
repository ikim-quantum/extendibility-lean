import ExtendibilityPaper.Geometry.SmoothLocalNearIdentity
import ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy

/-! # Compactly supported straightening to the actual affine differential

A map smooth on a neighborhood of zero with invertible differential there
can be made exactly affine on a smaller neighborhood by an actual ambient
isotopy. Both directions are jointly smooth, and one finite physical support
ball works for all times. All localization and perturbation bounds are derived.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def affineDiffeomorph (c : E) (L : E ≃L[ℝ] E) : E ≃ₘ[ℝ] E where
  toEquiv := {
    toFun := fun x => c+L x
    invFun := fun y => L.symm (y-c)
    left_inv := by intro x; simp
    right_inv := by intro y; simp }
  contMDiff_toFun := (contDiff_const.add L.contDiff).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

/-- The supported isotopy sends the actual original map to its affine
differential on a nonempty ball, rather than merely approximating it. -/
theorem exists_straightening {f : E → E} {U : Set E}
    (hU : IsOpen U) (h0U : (0:E)∈U) (hf : ContDiffOn ℝ ∞ f U)
    (L : E ≃L[ℝ] E) (hD : HasFDerivAt f L.toContinuousLinearMap 0) :
    ∃ r b : ℝ, 0<r ∧ 0<b ∧
      ∃ H : ℝ → E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ z, H 0 z=z) ∧
        (∀ x∈ball (0:E) r, H 1 (f x)=f 0+L x) ∧
        (∀ u z, z∉ball (f 0) b → H u z=z) := by
  let g : E → E := fun x => L.symm (f x-f 0)
  have hg : ContDiffOn ℝ ∞ g U :=
    L.symm.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)
  have hg0 : g 0=0 := by simp [g]
  have hgD : fderiv ℝ g 0=ContinuousLinearMap.id ℝ E := by
    have hh := L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (hD.sub_const (f 0))
    change HasFDerivAt g (L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap) 0 at hh
    rw [hh.fderiv]
    ext x
    simp
  obtain ⟨r,hr,G,hG,hagree,hfixed,hLip⟩ :=
    SmoothLocalNearIdentity.exists_globalization hU h0U hg hg0 hgD
  obtain ⟨J,hJ,hJi,hJ0,hJ1,hJfixed⟩ :=
    SmoothNearIdentityIsotopy.exists_isotopy G (by norm_num : (1/2:ℝ≥0)<1) hLip hG
  let a := affineDiffeomorph (f 0) L
  let H : ℝ → E ≃ₘ[ℝ] E := fun u => (a.symm.trans (J u).symm).trans a
  have hmap : ∀ u z, H u z=a ((J u).symm (a.symm z)) := fun _ _ => rfl
  have hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) :=
    a.contDiff.comp (hJi.comp (contDiff_fst.prodMk (a.symm.contDiff.comp contDiff_snd)))
  let b := 1+‖L.toContinuousLinearMap‖*(2*r)
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨r,b,hr,hb,H,hH,
    SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,?_,?_,?_⟩
  · intro z
    rw [hmap]
    have he : (J 0).symm (a.symm z)=a.symm z := by
      apply (J 0).injective
      change J 0 ((J 0).symm (a.symm z))=J 0 (a.symm z)
      rw [Diffeomorph.apply_symm_apply,hJ0]
    rw [he,Diffeomorph.apply_symm_apply]
  · intro x hx
    have hax : a.symm (f x)=G x := (hagree hx).symm
    rw [hmap,hax,← hJ1 x,Diffeomorph.symm_apply_apply]
    rfl
  · intro u z hz
    have houtside : a.symm z∉ball (0:E) (2*r) := by
      intro hin
      have hn : ‖a.symm z‖<2*r := by simpa only [mem_ball,dist_zero_right] using hin
      have hzrep : z-f 0=L (a.symm z) := by
        change z-f 0=L (L.symm (z-f 0))
        simp
      have hzb : z∈ball (f 0) b := by
        rw [mem_ball,dist_eq_norm,hzrep]
        calc
          ‖L (a.symm z)‖ ≤ ‖L.toContinuousLinearMap‖*‖a.symm z‖ := L.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖L.toContinuousLinearMap‖*(2*r) :=
            mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)
          _ < b := by dsimp [b]; linarith
      exact hz hzb
    have hj := hJfixed u (a.symm z) (hfixed _ houtside)
    have hji : (J u).symm (a.symm z)=a.symm z := by
      apply (J u).injective
      change J u ((J u).symm (a.symm z))=J u (a.symm z)
      rw [Diffeomorph.apply_symm_apply,hj]
    rw [hmap,hji,Diffeomorph.apply_symm_apply]


/-- The support can be confined to any prescribed open neighborhood of
the image of zero. This is an actual smooth ambient isotopy, even when
the original map is only defined smoothly near zero. -/
theorem exists_straightening_in_open {f : E → E} {U W : Set E}
    (hU : IsOpen U) (h0U : (0:E)∈U) (hf : ContDiffOn ℝ ∞ f U)
    (L : E ≃L[ℝ] E) (hD : HasFDerivAt f L.toContinuousLinearMap 0)
    (hW : IsOpen W) (h0W : f 0∈W) :
    ∃ r : ℝ, 0<r ∧ ∃ H : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
      (∀ z, H 0 z=z) ∧
      (∀ x∈ball (0:E) r, H 1 (f x)=f 0+L x) ∧
      (∀ u z, z∉W → H u z=z) := by
  let a := affineDiffeomorph (f 0) L
  let V := U∩a ⁻¹' W
  have hV : IsOpen V := hU.inter (hW.preimage a.continuous)
  have h0V : (0:E)∈V := by
    refine ⟨h0U,?_⟩
    change f 0+L 0∈W
    simpa only [map_zero,add_zero] using h0W
  let g : E → E := fun x => L.symm (f x-f 0)
  have hg : ContDiffOn ℝ ∞ g V :=
    (L.symm.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)).mono inter_subset_left
  have hg0 : g 0=0 := by simp [g]
  have hgD : fderiv ℝ g 0=ContinuousLinearMap.id ℝ E := by
    have hh := L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (hD.sub_const (f 0))
    change HasFDerivAt g (L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap) 0 at hh
    rw [hh.fderiv]
    ext x
    simp
  obtain ⟨r,hr,hsupport,G,hG,hagree,hfixed,hLip⟩ :=
    SmoothLocalNearIdentity.exists_globalization_within hV h0V hg hg0 hgD
  obtain ⟨J,hJ,hJi,hJ0,hJ1,hJfixed⟩ :=
    SmoothNearIdentityIsotopy.exists_isotopy G (by norm_num : (1/2:ℝ≥0)<1) hLip hG
  let H : ℝ → E ≃ₘ[ℝ] E := fun u => (a.symm.trans (J u).symm).trans a
  have hmap : ∀ u z, H u z=a ((J u).symm (a.symm z)) := fun _ _ => rfl
  have hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) :=
    a.contDiff.comp (hJi.comp (contDiff_fst.prodMk (a.symm.contDiff.comp contDiff_snd)))
  refine ⟨r,hr,H,hH,SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,?_,?_,?_⟩
  · intro z
    rw [hmap]
    have he : (J 0).symm (a.symm z)=a.symm z := by
      apply (J 0).injective
      change J 0 ((J 0).symm (a.symm z))=J 0 (a.symm z)
      rw [Diffeomorph.apply_symm_apply,hJ0]
    rw [he,Diffeomorph.apply_symm_apply]
  · intro x hx
    have hax : a.symm (f x)=G x := (hagree hx).symm
    rw [hmap,hax,← hJ1 x,Diffeomorph.symm_apply_apply]
    rfl
  · intro u z hz
    have houtside : a.symm z∉ball (0:E) (2*r) := by
      intro hin
      have hh := (hsupport (ball_subset_closedBall hin)).2
      exact hz (by simpa only [mem_preimage,Diffeomorph.apply_symm_apply] using hh)
    have hj := hJfixed u (a.symm z) (hfixed _ houtside)
    have hji : (J u).symm (a.symm z)=a.symm z := by
      apply (J u).injective
      change J u ((J u).symm (a.symm z))=J u (a.symm z)
      rw [Diffeomorph.apply_symm_apply,hj]
    rw [hmap,hji,Diffeomorph.apply_symm_apply]

/-- The linear equivalence is constructed from the actual differential;
the caller need only provide its bijectivity on the local smooth map. -/
theorem exists_straightening_of_fderiv_bijective {f : E → E} {U : Set E}
    (hU : IsOpen U) (h0U : (0:E)∈U) (hf : ContDiffOn ℝ ∞ f U)
    (hD : Function.Bijective (fderiv ℝ f 0)) :
    ∃ r b : ℝ, 0<r ∧ 0<b ∧
      ∃ H : ℝ → E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ z, H 0 z=z) ∧
        (∀ x∈ball (0:E) r, H 1 (f x)=f 0+fderiv ℝ f 0 x) ∧
        (∀ u z, z∉ball (f 0) b → H u z=z) := by
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hD).toContinuousLinearEquivOfContinuous
      (fderiv ℝ f 0).continuous
  have hf0 : DifferentiableAt ℝ f 0 :=
    (hf.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)
  exact exists_straightening hU h0U hf L hf0.hasFDerivAt

end ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening.affineDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening.exists_straightening,
      ``ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening.exists_straightening_in_open,
      ``ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening.exists_straightening_of_fderiv_bijective] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
