import ExtendibilityPaper.SectionNine.HairpinSeedGeometryHostRadius

/-! The moving capped disk and stationary annular observations inside the
uniform-radius host are actual material occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L : ℝ}

/-- The short starting disk includes the material attachment at its proximal
end and passes completely across the cylindrical insertion band. -/
def coreDisk (d : ℕ) :=
  (finger d (by norm_num : 0≤(46:ℝ))).similarity (-(21/2:ℝ) • axis d) (1/4) (by norm_num) (LinearIsometryEquiv.refl ℝ _)
def core (d : ℕ) {L : ℝ} (hL : 0≤L) := (coreDisk d).postcompose (stretch d hL)

private theorem core_coords (y : RoundBall.Source (d+2)) :
    -(43/4) ≤ (coreDisk d).map y 0 ∧ (coreDisk d).map y 0≤5/4 ∧
      ‖transverse d ((coreDisk d).map y)‖≤1/8 := by
  let z := (finger d (by norm_num : 0≤(46:ℝ))).map y
  have hh := finger_bounds (d:=d) (by norm_num : 0≤(46:ℝ)) (mem_range_self y)
  change -1≤z 0 ∧ z 0≤46+1 ∧ _ at hh
  have hm : (coreDisk d).map y= -(21/2:ℝ) • axis d+(1/4:ℝ) • z := rfl
  rw [hm]
  have h₀ : (-(21/2:ℝ) • axis d+(1/4:ℝ) • z) 0= -(21/2)+(1/4)*(z 0) := by simp [axis]
  have ht : transverse d (-(21/2:ℝ) • axis d+(1/4:ℝ) • z)=(1/4:ℝ) • transverse d z := by
    simp [transverse,axis,plane,add_smul,smul_sub,smul_smul]
  rw [h₀,ht,norm_smul]; norm_num
  exact ⟨by linarith [hh.1],by linarith [hh.2.1],by linarith [show ‖transverse d z‖≤1/2 from hh.2.2]⟩

private theorem core_preimage (y : RoundBall.Source (d+2)) :
    let z := (templateChart d).symm ((coreDisk d).map y)
    z∈RoundAnnulus.shell (d+2) (shellCenter d) 9 5 ∧ z 0≤1/4 := by
  let q := (coreDisk d).map y
  let z := (templateChart d).symm q
  have ez : templateChart d z=q := (templateChart d).apply_symm_apply q
  obtain ⟨ha,hb,ht⟩ := core_coords y
  change -(43/4)≤q 0 at ha
  change q 0≤5/4 at hb
  change ‖transverse d q‖≤1/8 at ht
  have ht' := congrArg norm (template_transverse z)
  rw [ez,norm_smul,Real.norm_eq_abs,abs_of_pos (radialScale_pos _)] at ht'
  have hs : ‖transverse d z‖≤1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right (radialScale_lower (q 0)) (norm_nonneg (transverse d z))]
  have hss : ‖transverse d z‖^2≤1/4 := by
    nlinarith [sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hs]
  have hz := template_axial z
  rw [ez,push_core hss] at hz
  have hzl : -(11/4)≤z 0 := by
    by_contra! h
    rw [shift_neg (by linarith : z 0≤ -1/4)] at hz
    linarith
  have hzr : z 0≤1/4 := by
    by_contra! h
    rw [shift_pos h.le] at hz
    linarith
  refine ⟨?_,hzr⟩
  change 9-5≤dist z (shellCenter d) ∧ dist z (shellCenter d)≤9
  have hd : dist z (shellCenter d)^2=(z 0-6)^2+‖transverse d z‖^2 := by
    rw [dist_eq_norm]; exact norm_sub_axis_sq d z 6
  have hu : (z 0-6)^2≤(35/4:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤z 0+11/4 by linarith) (show 0≤59/4-z 0 by linarith)]
  have hl : (23/4:ℝ)^2≤(z 0-6)^2 := by
    nlinarith [mul_nonneg (show 0≤1/4-z 0 by linarith) (show 0≤47/4-z 0 by linarith)]
  constructor <;> nlinarith [dist_nonneg (x:=z) (y:=shellCenter d),sq_nonneg ‖transverse d z‖]

/-- The core at length zero occupies the proximal sheet of the template.
The preimage bound distinguishes it from the second physical crossing. -/
theorem zero_core_coordinates {y : Hairpin.Ambient d} (hy : y∈(core d (le_refl (0:ℝ))).image) :
    ‖transverse d y‖≤1/8 ∧ (templateChart d).symm y 0≤1/4 := by
  obtain ⟨x,rfl⟩ := hy
  change ‖transverse d (stretch d _ ((coreDisk d).map x))‖≤1/8 ∧
    (templateChart d).symm (stretch d _ ((coreDisk d).map x)) 0≤1/4
  rw [stretch_apply]
  simp only [shift, zero_div, zero_mul, add_zero, zero_smul]
  exact ⟨(core_coords x).2.2,(core_preimage x).2⟩

private def shellChart (d : ℕ) := RoundAnnulus.physicalHomeomorph (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num)

def coreOccurrence (d : ℕ) : C(RoundBall.Source (d+2),RoundAnnulus.Source (d+2)) :=
  (⟨(shellChart d).symm,(shellChart d).symm.continuous⟩ : C(_,RoundAnnulus.Source (d+2))).comp
    ⟨fun y => ⟨(templateChart d).symm ((coreDisk d).map y),(core_preimage y).1⟩,
      ((templateChart d).symm.continuous.comp (coreDisk d).map.contMDiff.continuous).subtype_mk _⟩

private theorem original_core (y : RoundBall.Source (d+2)) :
    (initialShell d).map (coreOccurrence d y)=(templateChart d).symm ((coreDisk d).map y) :=
  congrArg Subtype.val ((shellChart d).apply_symm_apply _)

/-- The length-independent material label carries the whole capped disk at
every insertion length. -/
theorem inserted_core (hL : 0≤L) (y : RoundBall.Source (d+2)) :
    (inserted d hL).map (coreOccurrence d y)=(core d hL).map y := by
  have h := (core_preimage y).2
  rw [inserted_left hL _ (by rw [original_core]; linarith)]
  change stretch d hL (templateChart d ((initialShell d).map (coreOccurrence d y)))=_
  rw [original_core,(templateChart d).apply_symm_apply]; rfl

def markedRing (d : ℕ) := (ring d).postcompose (templateChart d)

private theorem old_ring (x : RoundAnnulus.Source (d+2)) :
    (initialShell d).map (ringOccurrence d x)=(ring d).map x := by
  rw [←host_zero]
  exact host_ring (by norm_num : 0≤(0:ℝ)) x

theorem inserted_ring (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) :
    (inserted d hL).map (ringOccurrence d x)=(markedRing d).map x := by
  let z := (ring d).map x
  have hz : (template d).map (ringOccurrence d x)=templateChart d z := congrArg (templateChart d) (old_ring x)
  change _=templateChart d z
  by_cases h : 4<z 0
  · rw [inserted_right hL _ (by rw [old_ring]; exact h),hz]
  rw [inserted_left hL _ (by rw [old_ring]; change z 0<5; linarith),hz,stretch_apply]
  suffices shiftLow : templateChart d z 0≤ -1/4 by simp [shift_neg shiftLow]
  rw [template_axial]
  by_cases hrad : 3/4≤‖transverse d z‖^2
  · simp [push_outside hrad,HairpinSeedGeometry.shift]; linarith
  have hdist := (ring_bound x).1
  change 13/2≤‖z-plane d 6 0‖ at hdist
  have he := norm_sub_axis_sq d z 6
  have hl : z 0≤ -1/4 := by
    by_contra! hh
    have ha : (z 0-6)^2≤(25/4:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤z 0+1/4 by linarith) (show 0≤49/4-z 0 by linarith)]
    nlinarith [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hdist]
  rw [shift_neg hl]; linarith

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.inserted_core,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.inserted_ring] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
