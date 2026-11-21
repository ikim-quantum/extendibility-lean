import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTemplateNormals

/-! Arbitrary insertion on the moving side of the fixed, cylindrical
shoulder. The opposite sheet is held pointwise fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L R : ℝ}
private def rawCoord (d : ℕ) (x : RoundAnnulus.Source (d+2)) := (initialShell d).map x 0
private theorem smooth_rawCoord (d : ℕ) : ContMDiff (𝓡∂ (d+2)) 𝓘(ℝ,ℝ) ∞ (rawCoord d) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).contMDiff.comp (initialShell d).map.contMDiff

private def newMap (d : ℕ) (L : ℝ) (x : RoundAnnulus.Source (d+2)) :=
  (template d).map x + ((1-Real.smoothTransition (rawCoord d x-4))*
    HairpinSeedGeometry.shift L ((template d).map x 0)) • axis d

theorem smooth_insert_map (d : ℕ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundAnnulus.Source (d+2) => newMap d z.1 z.2) := by
  let f := (template d).map
  have hsecond : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡∂ (d+2)) ∞ (Prod.snd : ℝ×RoundAnnulus.Source (d+2) → RoundAnnulus.Source (d+2)) := contMDiff_snd
  have hq := (smooth_rawCoord d).comp hsecond
  have hc := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).contMDiff.comp (f.contMDiff.comp hsecond)
  unfold newMap
  exact (f.contMDiff.comp contMDiff_snd).add
    (((contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp (hq.sub contMDiff_const))).mul
      (smooth_shift.contMDiff.comp (contMDiff_fst.prodMk_space hc))).smul contMDiff_const)

private theorem seam_low (x : RoundAnnulus.Source (d+2)) (h₁ : 4≤rawCoord d x) (h₂ : rawCoord d x≤5) :
    (template d).map x 0≤ -1/4 := by
  let z := (initialShell d).map x
  have hb : 4≤dist z (shellCenter d) := by have hh := (base_mem x).1; norm_num at hh; exact hh
  have hax : 4≤z 0 := h₁
  have hbx : z 0≤5 := h₂
  have hd := norm_sub_axis_sq d z 6
  change 4≤‖z-plane d 6 0‖ at hb
  have hs : 3/4≤‖transverse d z‖^2 := by
    have hh := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hb
    nlinarith [mul_nonneg (show 0≤z 0-4 by linarith) (show 0≤8-z 0 by linarith)]
  change templateChart d z 0≤_
  rw [template_axial,push_outside hs]; simp [HairpinSeedGeometry.shift]; linarith

theorem insertion_left (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) (h : rawCoord d x<5) :
    newMap d L x=stretch d hL ((template d).map x) := by
  rw [newMap,stretch_apply]
  rcases le_or_gt (rawCoord d x) 4 with k|k
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · rw [shift_neg (seam_low x k.le h.le)]; simp

theorem insertion_right (x : RoundAnnulus.Source (d+2)) (h : 4<rawCoord d x) :
    newMap d L x=(template d).map x := by
  rw [newMap]
  rcases le_or_gt 5 (rawCoord d x) with k|k
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp
  · rw [shift_neg (seam_low x h.le k.le)]; simp

private theorem smooth_slice (d : ℕ) (L : ℝ) : ContMDiff (𝓡∂ (d+2)) (𝓡 (d+2)) ∞ (newMap d L) := by
  let f := (template d).map
  have hq := smooth_rawCoord d
  have hc := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).contMDiff.comp f.contMDiff
  unfold newMap
  exact f.contMDiff.add
    (((contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp (hq.sub contMDiff_const))).mul
      (smooth_shift.contMDiff.comp (contMDiff_const.prodMk_space hc))).smul contMDiff_const)

private theorem local_injective_deriv (d : ℕ) {L : ℝ} (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) :
    Function.Injective (mfderiv (𝓡∂ (d+2)) (𝓡 (d+2)) (newMap d L) x) := by
    by_cases h : rawCoord d x<5
    · have he : newMap d L =ᶠ[𝓝 x] ((template d).postcompose (stretch d hL)).map :=
        ((smooth_rawCoord d).continuous.continuousAt.eventually_lt_const h).mono (fun y hy => insertion_left hL y hy)
      rw [he.mfderiv_eq]; exact ((template d).postcompose (stretch d hL)).differential_injective x
    · have he : newMap d L =ᶠ[𝓝 x] (template d).map :=
        ((smooth_rawCoord d).continuous.continuousAt.eventually_const_lt (by linarith : 4<rawCoord d x)).mono
          fun y hy => insertion_right y hy
      rw [he.mfderiv_eq]; exact (template d).differential_injective x

/-- A material annulus immersion obtained by stretching one side and
fixing the opposite side. The open overlap consists of fixed points. -/
def inserted (d : ℕ) {L : ℝ} (hL : 0≤L) :
    ImmersedRegion (d+2) (RoundAnnulus.Source (d+2)) (RoundAnnulus.Boundary (d+2)) where
  boundary := RoundAnnulus.boundary _
  map := ⟨newMap d L,smooth_slice d L⟩
  differential_injective := local_injective_deriv d hL

/-- Actual velocities of both material sheets. -/
theorem inserted_left (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) (h : (initialShell d).map x 0<5) :
    (inserted d hL).map x=stretch d hL ((template d).map x) := insertion_left hL x h

theorem inserted_right (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) (h : 4<(initialShell d).map x 0) :
    (inserted d hL).map x=(template d).map x := insertion_right x h

theorem inserted_zero (x : RoundAnnulus.Source (d+2)) :
    (inserted d (by norm_num : (0:ℝ)≤0)).map x=(template d).map x := by
  change newMap d 0 x=_
  simp [newMap,HairpinSeedGeometry.shift]

theorem initial_injective : Function.Injective (inserted d (by norm_num : (0:ℝ)≤0)).map := by
  intro x y he; rw [inserted_zero,inserted_zero] at he
  apply RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num)
  exact (templateChart d).injective he

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.inserted,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.initial_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
