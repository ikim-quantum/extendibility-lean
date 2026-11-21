import ExtendibilityPaper.Geometry.RoundBallTameSphere
import ExtendibilityPaper.SectionNine.RoundShellStraightening

/-! Extend an arbitrary smooth sphere marking radially on punctured space.
No isotopy of the sphere marking is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
abbrev SphereMark (d : ℕ) [NeZero d] := Diffeomorph (𝓡 (d-1)) (𝓡 (d-1))
  (RoundBall.Boundary d) (RoundBall.Boundary d) ∞

def unitDirection (x : Ambient d) : RoundBall.Boundary d :=
  RoundBall.RadialCollar.direction (RoundBall.boundaryBasepoint d) x

theorem unitDirection_val {x : Ambient d} (hx : x≠0) :
    (unitDirection x : Ambient d)=‖x‖⁻¹ • x := RoundBall.RadialCollar.direction_of_ne _ hx

theorem radial_unitDirection (x : Ambient d) : ‖x‖ • (unitDirection x : Ambient d)=x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [unitDirection_val hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem unitDirection_radial (n : RoundBall.Boundary d) {r : ℝ} (hr : 0<r) :
    unitDirection (r • n.val)=n := by
  have hn : ‖n.val‖=1 := mem_sphere_zero_iff_norm.mp n.property
  have h : ‖r • n.val‖=r := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn]
  apply Subtype.ext
  rw [unitDirection_val (norm_pos_iff.mp (h.symm ▸ hr)),h,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

def radialMark (φ : SphereMark d) (x : Ambient d) : Ambient d :=
  ‖x‖ • (φ (unitDirection x) : Ambient d)

theorem norm_radialMark (φ : SphereMark d) (x : Ambient d) : ‖radialMark φ x‖=‖x‖ := by
  rw [radialMark,norm_smul,Real.norm_eq_abs,abs_norm,mem_sphere_zero_iff_norm.mp (φ _).property,mul_one]

theorem radialMark_inverse (φ : SphereMark d) (x : Ambient d) :
    radialMark φ.symm (radialMark φ x)=x := by
  by_cases h : x=0
  · simp [h,radialMark]
  · rw [radialMark,norm_radialMark,show unitDirection (radialMark φ x)=φ (unitDirection x) from
      unitDirection_radial _ (norm_pos_iff.mpr h),Diffeomorph.symm_apply_apply,radial_unitDirection]

theorem radialMark_on_sphere (φ : SphereMark d) (n : RoundBall.Boundary d) {r : ℝ} (hr : 0<r) :
    radialMark φ (r • n.val)=r • (φ n : Ambient d) := by
  rw [radialMark,unitDirection_radial _ hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    mem_sphere_zero_iff_norm.mp n.property,mul_one]

theorem smooth_unitDirection {x : Ambient d} (hx : x≠0) :
    ContMDiffAt (𝓡 d) (𝓡 (d-1)) ∞ unitDirection x := by
  let U := ({0} : Set (Ambient d))ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have h : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun z : Ambient d => (unitDirection z : Ambient d)) U := by
    apply ContMDiffOn.congr (f := fun z : Ambient d => ‖z‖⁻¹ • z)
    · apply ContDiffOn.contMDiffOn
      intro z hz
      exact (((contDiffAt_norm ℝ (show z≠0 from hz)).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id).contDiffWithinAt
    · intro z hz; exact unitDirection_val hz
  exact ((RoundBall.contMDiffOn_into_sphere d ho h) x hx).contMDiffAt (ho.mem_nhds hx)

theorem smooth_radialMark (φ : SphereMark d) {x : Ambient d} (hx : x≠0) :
    ContDiffAt ℝ ∞ (radialMark φ) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contDiffAt_norm ℝ hx).contMDiffAt.smul
    ((RoundBall.contMDiff_boundary_coe d).contMDiffAt.comp _ (φ.contMDiff.contMDiffAt.comp _ (smooth_unitDirection hx)))

theorem regular_radialMark (φ : SphereMark d) {x : Ambient d} (hx : x≠0) :
    Injective (fderiv ℝ (radialMark φ) x) := by
  have pos := norm_pos_iff.mpr hx
  rw [←norm_radialMark φ x] at pos
  have hd := fderiv_comp x ((smooth_radialMark φ.symm (norm_pos_iff.mp pos)).differentiableAt (by simp))
    ((smooth_radialMark φ hx).differentiableAt (by simp))
  rw [show radialMark φ.symm ∘ radialMark φ=id from funext (radialMark_inverse φ),fderiv_id] at hd
  intro a b he
  have h := congrArg (fderiv ℝ (radialMark φ.symm) (radialMark φ x)) he
  exact (DFunLike.congr_fun hd a).trans (h.trans (DFunLike.congr_fun hd b).symm)

end ExtendibilityPaper.SectionNine.BridgeSpine
