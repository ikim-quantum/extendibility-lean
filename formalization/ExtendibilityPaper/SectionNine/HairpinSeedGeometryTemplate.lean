import ExtendibilityPaper.SectionNine.HairpinSeedGeometryShoulder
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryHost

/-! An embedded reference annulus with the fixed cylindrical shoulder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin
variable {d : ℕ}


private def meridian (d : ℕ) := normalFrame (axis d) (by simp [axis])
private theorem frame_coords (z : Hairpin.Ambient d) :
    ((meridian d).symm z).2=z 0 ∧ (((meridian d).symm z).1 : Hairpin.Ambient d)=transverse d z := by
  rw [meridian,normalFrame_symm_apply,coe_projectionToHyperplane,horizontalProjection_apply]
  simp [transverse,plane,axis,EuclideanSpace.inner_single_left]

private def lift (d : ℕ) : Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d :=
  let F := meridian d
  let a (u : normalHyperplane (axis d)) := push (‖(u:Hairpin.Ambient d)‖^2) / 2
  have ha : ContDiff ℝ ∞ a := by
    dsimp [a]; exact (smooth_push.comp ((contDiff_norm_sq ℝ).comp (normalHyperplane (axis d)).subtypeL.contDiff)).div_const 2
  F.symm.toDiffeomorph.trans ((verticalStretchDiffeomorph (b:=1/2) (by norm_num)
    ha ha (fun u => div_nonneg (push_nonneg (sq_nonneg _)) (by norm_num))).trans F.toDiffeomorph)

private theorem lifted (z : Hairpin.Ambient d) :
    lift d z = z+HairpinSeedGeometry.shift (push (‖transverse d z‖^2)) (z 0) • axis d := by
  let F := meridian d
  let u := ((F.symm z).1 : Hairpin.Ambient d)
  have hu : u=transverse d z := (frame_coords z).2
  have hv : (F.symm z).2=z 0 := (frame_coords z).1
  have he : u+(F.symm z).2 • axis d=z := F.apply_symm_apply z
  rw [hv] at he
  change u+(push (‖u‖^2)/2+(F.symm z).2+push (‖u‖^2)/2*verticalStretchSign (1/2) (F.symm z).2) • axis d=_
  rw [hv,show push (‖u‖^2)/2+z 0+push (‖u‖^2)/2*verticalStretchSign (1/2) (z 0) =
    z 0+HairpinSeedGeometry.shift (push (‖u‖^2)) (z 0) by unfold HairpinSeedGeometry.shift; ring,
    add_smul,←add_assoc,he,hu]

private def rescale (k : ℝ→ℝ) (z : Hairpin.Ambient d) := plane d (z 0) 0+k (z 0) • transverse d z
private theorem rescale_axial (k : ℝ→ℝ) (z:Hairpin.Ambient d) : rescale k z 0=z 0 := by simp [rescale,transverse]
private theorem rescale_transverse (k : ℝ→ℝ) (z:Hairpin.Ambient d) : transverse d (rescale k z)=k (z 0) • transverse d z := by
  unfold transverse; rw [rescale_axial]; simp [rescale,transverse]
private theorem undo_rescale (k l : ℝ→ℝ) (h : ∀t,l t*k t=1) (z:Hairpin.Ambient d) :
    rescale l (rescale k z)=z := by
  rw [rescale,rescale_axial,rescale_transverse,smul_smul,h,one_smul]; simp [transverse]

private theorem smooth_rescale {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (rescale (d:=d) k) := by
  unfold rescale transverse plane; fun_prop

private def radial (d : ℕ) : Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d where
  toFun := rescale radialScale
  invFun := rescale (fun t => (radialScale t)⁻¹)
  left_inv := undo_rescale _ _ (fun x => inv_mul_cancel₀ (radialScale_pos x).ne')
  right_inv := undo_rescale _ _ (fun x => mul_inv_cancel₀ (radialScale_pos x).ne')
  contMDiff_toFun := (smooth_rescale smooth_radialScale).contMDiff
  contMDiff_invFun := by
    have hh := smooth_radialScale.inv (fun x => (radialScale_pos x).ne')
    exact (smooth_rescale hh).contMDiff

/-- One fixed ambient change of coordinates applied to the embedded annulus.
The translated insertion plane is now the origin. -/
def templateChart (d : ℕ) : Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d :=
  ((lift d).trans (ambientSimilarity (-(8:ℝ) • axis d) 1 one_pos (LinearIsometryEquiv.refl ℝ _))).trans (radial d)

def template (d : ℕ) := (initialShell d).postcompose (templateChart d)

theorem template_axial (z : Hairpin.Ambient d) : templateChart d z 0 =
    z 0+HairpinSeedGeometry.shift (push (‖transverse d z‖^2)) (z 0)-8 := by
  change rescale _ _ 0=_
  rw [rescale_axial]
  change (-(8:ℝ) • axis d+(1:ℝ) • lift d z) 0=_
  rw [one_smul,lifted]; simp [axis]; ring

theorem template_transverse (z : Hairpin.Ambient d) : transverse d (templateChart d z) =
    radialScale (templateChart d z 0) • transverse d z := by
  change transverse d (rescale _ _) = radialScale (rescale _ _ 0) • _
  rw [rescale_axial,rescale_transverse]
  congr 1
  change transverse d (-(8:ℝ) • axis d+(1:ℝ) • lift d z)=_
  rw [one_smul,lifted]
  simp [transverse,plane,axis,add_smul]

private theorem inner_left (z : Hairpin.Ambient d) (hz : dist z (shellCenter d)=4) (h : z 0<5)
    (hs : ‖transverse d z‖^2≤1) :
    z 0=wall (‖transverse d z‖^2) := by
  have he := norm_sub_axis_sq d z 6
  have hdist : ‖z-plane d 6 0‖=4 := hz
  rw [hdist] at he
  rw [wall_eq hs]
  have hsqrt := Real.sq_sqrt (by linarith : 0≤16-‖transverse d z‖^2)
  nlinarith [Real.sqrt_nonneg (16-‖transverse d z‖^2),
    mul_self_inj_of_nonneg (show 0≤6-z 0 by linarith) (Real.sqrt_nonneg (16-‖transverse d z‖^2))]

/-- On the active sheet, the outer boundary and the transition region never
enter the insertion band. Its only boundary there is the exact cylinder. -/
theorem template_boundary_cylindrical (z : Hairpin.Ambient d) (hside : z 0<5)
    (hface : dist z (shellCenter d)=4 ∨ dist z (shellCenter d)=9)
    (hb : |templateChart d z 0|<1) : ‖transverse d (templateChart d z)‖^2=1/2 := by
  let s := ‖transverse d z‖^2
  have hs : 0≤s := sq_nonneg _
  have hz := template_axial z
  have hsmall : s<3/4 := by
    by_contra! h
    rw [show push (‖transverse d z‖^2)=0 from push_outside h] at hz
    simp [HairpinSeedGeometry.shift] at hz
    linarith [(abs_lt.mp hb).1]
  have hc : -1/4<z 0 := by
    by_contra! h
    rw [shift_neg h] at hz
    linarith [(abs_lt.mp hb).1]
  have hinner : dist z (shellCenter d)=4 := by
    rcases hface with h|h
    · exact h
    · have he := norm_sub_axis_sq d z 6
      rw [show ‖z-plane d 6 0‖=9 from h] at he
      have ha : (z 0-6)^2≤(25/4:ℝ)^2 := by
        nlinarith [mul_nonneg (show 0≤z 0+1/4 by linarith) (show 0≤49/4-z 0 by linarith)]
      change ‖transverse d z‖^2<3/4 at hsmall
      nlinarith
  have hh := inner_left z hinner hside (by linarith : s≤1)
  have hw := (wall_bounds hs (by linarith : s≤1)).1
  have hxx : templateChart d z 0=wall s+push s-8 := by rw [hz,shift_pos (by linarith : 1/4≤z 0),hh]
  rw [template_transverse,norm_smul,Real.norm_eq_abs,abs_of_pos (radialScale_pos _),mul_pow]
  exact cylindrical_wall hs (by linarith) hxx hb

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.template,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.template_boundary_cylindrical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
