import ExtendibilityPaper.SectionNine.BridgeFrameNormalAnnulus
import ExtendibilityPaper.Geometry.NormalOffsetCurvature

/-! The two boundary faces of a normal shell are parallel hypersurfaces.
Their collar and curvature radii are controlled by the original radius and
the shell thickness, uniformly in a deformation. -/
noncomputable section
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
  (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j)
  (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
  {w R : ℝ} (hw : 0<w) (hwR : w<R) (curv : f.CurvatureBound n R)
local notation "shell" => normalAnnulus n j sj rj hw hwR curv
private def offset (w : ℝ) : RoundAnnulus.Boundary d → ℝ := Sum.elim (fun _ => -w) (fun _ => 0)
private def sign : RoundAnnulus.Boundary d → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
private abbrev proj := RoundAnnulus.RadialCollar.boundaryProjection d
private abbrev angle := j ∘ proj (d:=d)
include sj in
private theorem smoothAngle : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (angle j) :=
  sj.comp (RoundAnnulus.RadialCollar.contMDiff_boundaryProjection d)

omit [NeZero d] in
private theorem face_local (z : RoundAnnulus.Boundary d) :
    ∀ᶠ y in 𝓝 z, offset w y=offset w z ∧ sign y=sign z := by
  cases z with
  | inl x =>
    filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self (f:=Sum.inl) x)]
    rintro _ ⟨y,rfl⟩; exact ⟨rfl,rfl⟩
  | inr x =>
    filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self (f:=Sum.inr) x)]
    rintro _ ⟨y,rfl⟩; exact ⟨rfl,rfl⟩

private theorem face_map (z : RoundAnnulus.Boundary d) :
    (shell).boundaryMap z=f.normalOffset n (offset w z) (angle j z) := by
  cases z with
  | inl x =>
    change f.boundaryMap (j x)+(w*((0:ℝ)-1)) • n.map (j x)=f.boundaryMap (j x)+(-w) • n.map (j x)
    simp
  | inr x =>
    change f.boundaryMap (j x)+(w*((1:ℝ)-1)) • n.map (j x)=f.boundaryMap (j x)+(0:ℝ) • n.map (j x)
    simp

private def field (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j) : C^∞⟮𝓡 (d-1), RoundAnnulus.Boundary d; 𝓡 d, Ambient d⟯ :=
  ⟨fun z => sign z • n.map (angle j z), ((contMDiff_const.sumElim contMDiff_const :
    ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (sign (d:=d)))).smul (n.map.contMDiff.comp (smoothAngle j sj))⟩

private theorem boundary_derivative (z : RoundAnnulus.Boundary d) :
    (shell).boundaryDerivative z=(f.normalOffsetDerivative n (offset w z) (angle j z)).comp
      (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (angle j) z) := by
  have eq : ((shell).boundaryMap : RoundAnnulus.Boundary d → Ambient d) =ᶠ[𝓝 z]
      f.normalOffset n (offset w z) ∘ angle j := by
    filter_upwards [face_local (w:=w) z] with y hy
    rw [face_map n j sj rj hw hwR curv,hy.1]; rfl
  have smooth : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (f.normalOffset n (offset w z)) :=
    f.boundaryMap.contMDiff.add ((contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (fun _ : N => offset w z)).smul n.map.contMDiff)
  exact eq.mfderiv_eq.trans (mfderiv_comp z (smooth.mdifferentiableAt (by simp)) ((smoothAngle j sj).mdifferentiableAt (by simp)))

private theorem field_derivative (z : RoundAnnulus.Boundary d) :
    mvfderiv (𝓡 (d-1)) (field n j sj) z=sign z • ((n.derivative (angle j z)).comp
      (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (angle j) z)) := by
  have eq : (field n j sj : RoundAnnulus.Boundary d → Ambient d) =ᶠ[𝓝 z]
      sign z • (n.map ∘ angle j) := by
    filter_upwards [face_local (w:=(0:ℝ)) z] with y hy
    change sign y • n.map (angle j y)=sign z • n.map (angle j y)
    rw [hy.2]
  have sm := n.map.contMDiff.comp (smoothAngle j sj)
  calc
    _ = mfderiv (𝓡 (d-1)) (𝓡 d) (sign z • (n.map ∘ angle j)) z := eq.mfderiv_eq
    _ = sign z • mfderiv (𝓡 (d-1)) (𝓡 d) (n.map ∘ angle j) z :=
      const_smul_mfderiv (sm.mdifferentiableAt (by simp)) _
    _ = _ := congrArg (fun L : TangentSpace (𝓡 (d-1)) z →L[ℝ] Ambient d => sign z • L)
      (mfderiv_comp z (n.map.contMDiff.mdifferentiableAt (by simp)) ((smoothAngle j sj).mdifferentiableAt (by simp)))

def shellNormal : (shell).UnitNormal where
  map := field n j sj
  norm_one z := by
    change ‖sign z • n.map _‖=1
    rw [norm_smul,n.norm_one,mul_one,Real.norm_eq_abs]
    cases z <;> norm_num [sign]
  orthogonal z v := by
    rw [boundary_derivative n j sj rj hw hwR curv]
    change inner ℝ (f.normalOffsetDerivative n _ _ _) (sign z • n.map _)=0
    rw [real_inner_smul_right,f.normalOffset_derivative_orthogonal,mul_zero]

theorem shell_curvature {q : ℝ} (hq : q≤R-w) :
    (shell).CurvatureBound (shellNormal n j sj rj hw hwR curv) q := by
  intro z v
  have h := curv.normalOffset_curvature_estimate (offset w z) (angle j z)
    (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (angle j) z v)
  have off : |offset w z|≤w := by cases z <;> simp [offset,abs_of_pos hw,hw.le]
  have unit : |sign z|=1 := by cases z <;> norm_num [sign]
  rw [boundary_derivative n j sj rj hw hwR curv]
  change q * ‖mvfderiv (𝓡 (d-1)) (field n j sj) z v‖≤_
  rw [field_derivative,smul_apply,norm_smul,Real.norm_eq_abs,unit,one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith : q≤R-|offset w z|) (norm_nonneg _)).trans h

def shellCollar {q : ℝ} (hq : q≤w/2) :
    (shell).InnerNormalCollar (shellNormal n j sj rj hw hwR curv) q where
  chart := (RoundAnnulus.collar d 0 (2*w) w q hw (by linarith) hq).chart
  source_eq := rfl
  smooth := (RoundAnnulus.collar d 0 (2*w) w q hw (by linarith) hq).smooth
  smooth_symm := (RoundAnnulus.collar d 0 (2*w) w q hw (by linarith) hq).smooth_symm
  boundary_eq := RoundAnnulus.RadialCollar.chart_boundary d w q hw hq
  normal_formula z hz := by
    rcases z with ⟨k,t⟩
    cases k with
    | inl x =>
      change _ + (w*((RoundAnnulus.RadialCollar.forward d w (Sum.inl x,t)).2.val-1)) • _ =
        (shell).boundaryMap (.inl x) - t.val 0 • ((-1:ℝ) • n.map (j x))
      rw [RoundAnnulus.RadialCollar.forward_left_val d w q hw hq x t hz,face_map]
      change f.boundaryMap (j x) + (w*(t.val 0/w-1)) • n.map (j x) =
        (f.boundaryMap (j x) + (-w) • n.map (j x)) - t.val 0 • ((-1:ℝ) • n.map (j x))
      rw [show w*(t.val 0/w-1)=(-w)+t.val 0 by field_simp; ring,add_smul,neg_one_smul,smul_neg,sub_neg_eq_add,add_assoc]
    | inr x =>
      change _ + (w*((RoundAnnulus.RadialCollar.forward d w (Sum.inr x,t)).2.val-1)) • _ =
        (shell).boundaryMap (.inr x) - t.val 0 • ((1:ℝ) • n.map (j x))
      rw [RoundAnnulus.RadialCollar.forward_right_val d w q hw hq x t hz,face_map]
      change f.boundaryMap (j x) + (w*((1-t.val 0/w)-1)) • n.map (j x) =
        (f.boundaryMap (j x) + (0:ℝ) • n.map (j x)) - t.val 0 • ((1:ℝ) • n.map (j x))
      rw [show w*((1-t.val 0/w)-1)= -(t.val 0) by field_simp; ring,zero_smul,add_zero,one_smul,neg_smul,sub_eq_add_neg]

end ExtendibilityPaper.SectionNine.GeometricCollar
