import ExtendibilityPaper.Geometry.RoundAnnulusBoundary

/-! Injectivity of the genuine radial annulus differential, including at
the two interval endpoints. The interval derivative is taken in its actual
half-space charts; its orientation at the endpoint is not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
variable (d : ℕ) [NeZero d]

theorem radialBoundaryMap_derivative_injective (center : Ambient d) (L w : ℝ)
    (hL : 0 < L) (hinner : 0 < L-w) (n : Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (radialBoundaryMap d center L w) n) := by
  change Function.Injective (mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) n)
  cases n with
  | inl n =>
    rw [radialBoundaryMap_derivative_outer]
    intro v z he
    apply RoundBall.boundary_coe_derivative_injective d n
    exact smul_right_injective (Ambient d) hL.ne' he
  | inr n =>
    rw [radialBoundaryMap_derivative_inner]
    intro v z he
    apply RoundBall.boundary_coe_derivative_injective d n
    exact smul_right_injective (Ambient d) hinner.ne' he

private theorem interval_derivative_injective (t : Icc (0:ℝ) 1) :
    Function.Injective (mvfderiv (𝓡∂ 1) (fun t : Icc (0:ℝ) 1 => (t : ℝ)) t) :=
  (isImmersionOfComplement_subtypeVal_Icc (x := 0) (y := 1) (n := ∞)).mfderiv_injective
    (by simp) t

/-- The radial derivative splits into a tangential sphere term and the
actual interval derivative in the normal direction. -/
theorem physicalMap_derivative_apply (center : Ambient d) (L w : ℝ) (p : Source d)
    (v : TangentSpace ((𝓡 (d-1)).prod (𝓡∂ 1)) p) :
    mvfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (physicalMap d center L w) p v =
      radius d L w p •
        mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) p.1 v.1 -
      (w * mvfderiv (𝓡∂ 1) (fun t : Icc (0:ℝ) 1 => (t : ℝ)) p.2 v.2) •
        (p.1 : Ambient d) := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let q : Source d → Ambient d := fun p => (p.1 : Ambient d)
  let t : Source d → ℝ := fun p => p.2.val
  have hq : MDifferentiableAt I (𝓡 d) q p :=
    ((RoundBall.contMDiff_boundary_coe d).comp contMDiff_fst).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt I 𝓘(ℝ,ℝ) t p :=
    (contMDiff_subtypeVal_Icc.comp (contMDiff_snd (n := ∞))).mdifferentiableAt (by simp)
  have hqD : mvfderiv I q p v = mvfderiv (𝓡 (d-1))
      (fun n : RoundBall.Boundary d => (n : Ambient d)) p.1 v.1 := by
    have h := mvfderiv_comp_apply p
      ((RoundBall.contMDiff_boundary_coe d).mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓡 (d-1)) (I' := 𝓡∂ 1)) v
    rw [mfderiv_fst] at h
    exact h
  have htD : mvfderiv I t p v =
      mvfderiv (𝓡∂ 1) (fun t : Icc (0:ℝ) 1 => (t : ℝ)) p.2 v.2 := by
    have h := mvfderiv_comp_apply p
      ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
      (mdifferentiableAt_snd (I := 𝓡 (d-1)) (I' := 𝓡∂ 1)) v
    rw [mfderiv_snd] at h
    exact h
  have hr : MDifferentiableAt I 𝓘(ℝ,ℝ) (radius d L w) p :=
    mdifferentiableAt_const.sub (mdifferentiableAt_const.mul ht)
  have hrD : mvfderiv I (radius d L w) p v =
      -(w * mvfderiv (𝓡∂ 1) (fun t : Icc (0:ℝ) 1 => (t : ℝ)) p.2 v.2) := by
    change mvfderiv I ((fun _ : Source d => L) - (fun _ => w) * t) p v = _
    rw [mvfderiv_sub mdifferentiableAt_const (mdifferentiableAt_const.mul ht),
      mvfderiv_mul mdifferentiableAt_const ht,mvfderiv_const,mvfderiv_const]
    simp only [smul_zero,add_zero,zero_sub,neg_apply,smul_apply,smul_eq_mul,htD]
  change mvfderiv I ((fun _ : Source d => center) + (radius d L w) • q) p v = _
  rw [mvfderiv_add mdifferentiableAt_const (hr.smul hq),mvfderiv_const,
    zero_add,mvfderiv_smul hr hq]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    hqD,hrD,neg_smul,← sub_eq_add_neg]
  rfl

/-- No tangential vector of the native sphere-times-interval source is
collapsed by the physical radial map, even on either boundary component. -/
theorem physicalMap_derivative_injective (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (p : Source d) :
    Function.Injective (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (physicalMap d center L w) p) := by
  change Function.Injective (mvfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (physicalMap d center L w) p)
  have hker : ∀ v : TangentSpace ((𝓡 (d-1)).prod (𝓡∂ 1)) p,
      mvfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (physicalMap d center L w) p v = 0 → v = 0 := by
    intro v hv
    rw [physicalMap_derivative_apply] at hv
    have ho : inner ℝ (mvfderiv (𝓡 (d-1))
        (fun n : RoundBall.Boundary d => (n : Ambient d)) p.1 v.1) (p.1 : Ambient d) = 0 :=
      RoundBall.boundary_coe_derivative_orthogonal d p.1 v.1
    have hn : ‖(p.1 : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    have hh := congrArg (fun x : Ambient d => inner ℝ x (p.1 : Ambient d)) hv
    simp only [inner_sub_left,real_inner_smul_left,ho,mul_zero,real_inner_self_eq_norm_sq,
      hn,one_pow,mul_one,zero_sub,inner_zero_left,neg_eq_zero] at hh
    have ht : mvfderiv (𝓡∂ 1) (fun t : Icc (0:ℝ) 1 => (t : ℝ)) p.2 v.2 = 0 :=
      (mul_eq_zero.mp hh).resolve_left hw.ne'
    have hv2 : v.2 = 0 := interval_derivative_injective p.2 (ht.trans (map_zero _).symm)
    rw [ht,mul_zero,zero_smul,sub_zero] at hv
    have hs : mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) p.1 v.1 = 0 :=
      (smul_eq_zero.mp hv).resolve_left (radius_pos d L w hw.le hwL p).ne'
    have hv1 : v.1 = 0 := RoundBall.boundary_coe_derivative_injective d p.1
      (hs.trans (map_zero _).symm)
    exact Prod.ext hv1 hv2
  intro v z hvz
  have h := hker (v-z) (by rw [map_sub,hvz,sub_self])
  exact sub_eq_zero.mp h

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.radialBoundaryMap_derivative_injective,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_derivative_apply,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_derivative_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
