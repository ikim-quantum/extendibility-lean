import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSheetLifts

/-! # The side of the narrow annulus represented by the proximal core

Where the narrow annulus intersects the original finger, its axial
coordinate is bounded above by the graph of its inner sphere. This bound
distinguishes a true attaching face from a later physical crossing. -/
noncomputable section
open Set Metric Function Topology Real
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
variable {d : ℕ}

theorem proximal_shell_graph {y : Hairpin.Ambient d} (core : y∈(Shoulder.core d (le_refl (0:ℝ))).image)
    (shell : y∈range (innerRing d).map) :
    ‖transverse d y‖≤1/8 ∧ y 0≤graphHeight (‖transverse d y‖^2)-8 ∧ y 0≤ -8 := by
  let z := (templateChart d).symm y
  have image : templateChart d z=y := (templateChart d).apply_symm_apply y
  obtain ⟨narrow,axial⟩ := zero_core_coordinates core
  have low : 7≤dist z (shellCenter d) := by
    obtain ⟨x,hx⟩ := shell
    change templateChart d (RoundAnnulus.physicalMap (d+2) (shellCenter d) 8 1 x)=y at hx
    have same : z=RoundAnnulus.physicalMap (d+2) (shellCenter d) 8 1 x :=
      (templateChart d).injective (image.trans hx.symm)
    rw [same,RoundAnnulus.dist_physicalMap (d+2) (shellCenter d) 8 1 (by norm_num) (by norm_num)]
    unfold RoundAnnulus.radius
    norm_num
    linarith [x.2.property.1,x.2.property.2]
  have formula : dist z (shellCenter d)^2=(z 0-6)^2+‖transverse d z‖^2 := by
    rw [dist_eq_norm]; exact norm_sub_axis_sq d z 6
  have tr := congrArg norm (template_transverse z)
  rw [image,norm_smul,Real.norm_eq_abs,abs_of_pos (radialScale_pos _)] at tr
  have sz : ‖transverse d z‖≤1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right (radialScale_lower (y 0)) (norm_nonneg (transverse d z))]
  have sq : ‖transverse d z‖^2≤1 := by nlinarith [sq_nonneg (‖transverse d z‖-1/4),sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr sz]
  have lo49 : 49≤dist z (shellCenter d)^2 := by nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ)≤7) (dist_nonneg) |>.mpr low]
  have left : z 0≤ -1/4 := by
    change z 0≤1/4 at axial
    by_contra! bad
    nlinarith [mul_nonneg (show 0≤z 0+1/4 by linarith) (show 0≤49/4-z 0 by linarith)]
  have ax := template_axial z
  rw [image,shift_neg left,add_zero] at ax
  have scale : radialScale (y 0)=1 := by
    change (√(1-((1-smoothTransition ((y 0)-1))*smoothTransition ((y 0)+2)*(y 0))/8))⁻¹=1
    rw [smoothTransition.zero_of_nonpos (by linarith : y 0+2≤0)]
    norm_num
  rw [scale,one_mul] at tr
  rw [tr,graphHeight_eq sq]
  have sqroot : √(49-‖transverse d z‖^2)≤6-z 0 :=
    (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  exact ⟨tr ▸ narrow,by linarith,by linarith⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.proximal_shell_graph
