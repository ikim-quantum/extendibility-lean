import ExtendibilityPaper.Geometry.RoundAnnulusTame
import ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothHoledBallOuterCollar

/-! # The literal round holed ball and the native radial annulus

The scalar-defined source uses its constructed regular-sublevel atlas. Its
identification with the native sphere-times-interval annulus is physical and
smooth in both directions; no source or atlas equivalence is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.RoundHoledBallReparametrization

variable {d : ℕ} [NeZero d]

def holeFunction (c : Ambient d) (z : Ambient d) : ℝ := ‖z-c‖^2

omit [NeZero d] in
theorem contDiff_holeFunction (c : Ambient d) : ContDiff ℝ ∞ (holeFunction c) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

variable (c : Ambient d) {ρ L : ℝ} (hρ : 0<ρ) (hρL : ρ<L)

include hρ hρL in
omit [NeZero d] in
theorem hole_subset_ball : {z | holeFunction c z≤ρ^2} ⊆ ball c L := by
  intro z hz
  change ‖z-c‖^2≤ρ^2 at hz
  change dist z c<L
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (z-c)]

include hρ in
omit [NeZero d] in
theorem hole_regular (z : {z : Ambient d | holeFunction c z=ρ^2}) :
    0<‖fderiv ℝ (holeFunction c) z.val‖ := by
  have he : ‖z.val-c‖=ρ := by
    have hz := z.property
    change ‖z.val-c‖^2=ρ^2 at hz
    nlinarith [norm_nonneg (z.val-c)]
  have hd : fderiv ℝ (holeFunction c) z.val=(2:ℝ) • innerSL ℝ (z.val-c) := by
    have h := (hasStrictFDerivAt_norm_sq (z.val-c)).hasFDerivAt.comp z.val
      ((hasFDerivAt_id z.val).sub_const c)
    change fderiv ℝ (fun y : Ambient d => ‖y-c‖^2) z.val = _
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id,two_smul] using h.fderiv
  rw [hd,norm_smul,innerSL_apply_norm,he]
  simpa only [Real.norm_ofNat] using (mul_pos (by norm_num : (0:ℝ)<2) hρ)

abbrev Source (c : Ambient d) (ρ L : ℝ) := SmoothHoledBall.Source (holeFunction c) (ρ^2) c L
abbrev Boundary (c : Ambient d) (ρ L : ℝ) := SmoothHoledBall.Boundary (holeFunction c) (ρ^2) c L

include hρ hρL in
omit [NeZero d] in
theorem sublevel_eq_shell :
    {z | SmoothHoledBall.definingFunction (holeFunction c) (ρ^2) c L z≤0} =
      RoundAnnulus.shell d c L (L-ρ) := by
  rw [SmoothHoledBall.sublevel_eq (hρ.trans hρL) (hole_subset_ball c hρ hρL)]
  ext z
  change (dist z c≤L ∧ ¬‖z-c‖^2<ρ^2) ↔ L-(L-ρ)≤dist z c ∧ dist z c≤L
  rw [dist_eq_norm]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨by nlinarith [norm_nonneg (z-c)],hl⟩
  · rintro ⟨hr,hl⟩
    exact ⟨hl,by nlinarith [norm_nonneg (z-c)]⟩

def sourceHomeomorph : RoundAnnulus.Source d ≃ₜ Source c ρ L :=
  (RoundAnnulus.physicalHomeomorph d c L (L-ρ) (by linarith) (by linarith)).trans
    (Homeomorph.setCongr (sublevel_eq_shell c hρ hρL).symm)

@[simp] theorem sourceHomeomorph_apply_val (x : RoundAnnulus.Source d) :
    (sourceHomeomorph c hρ hρL x).val=RoundAnnulus.physicalMap d c L (L-ρ) x := rfl

include hρ hρL in
omit [NeZero d] in
theorem source_radius_bounds (z : Source c ρ L) : ρ≤‖z.val-c‖ ∧ ‖z.val-c‖≤L := by
  have h : z.val∈RoundAnnulus.shell d c L (L-ρ) := by
    rw [← sublevel_eq_shell c hρ hρL]
    exact z.property
  simpa only [RoundAnnulus.shell,mem_ofPred_eq,sub_sub_cancel,dist_eq_norm] using h

def sourceDirection (z : Source c ρ L) : RoundBall.Boundary d :=
  ⟨‖z.val-c‖⁻¹ • (z.val-c),by
    have hn : ‖z.val-c‖≠0 := ne_of_gt (hρ.trans_le (source_radius_bounds c hρ hρL z).1)
    simp only [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ hn]⟩

def sourceDepth (z : Source c ρ L) : Icc (0:ℝ) 1 :=
  ⟨(L-‖z.val-c‖)/(L-ρ),
    div_nonneg (sub_nonneg.mpr (source_radius_bounds c hρ hρL z).2) (by linarith),
    (div_le_one (by linarith : 0<L-ρ)).mpr (by
      have := (source_radius_bounds c hρ hρL z).1
      linarith)⟩

theorem sourceHomeomorph_symm_eq (z : Source c ρ L) :
    (sourceHomeomorph c hρ hρL).symm z =
      (sourceDirection c hρ hρL z,sourceDepth c hρ hρL z) := by
  apply (sourceHomeomorph c hρ hρL).injective
  apply Subtype.ext
  rw [Homeomorph.apply_symm_apply,sourceHomeomorph_apply_val]
  have hn : ‖z.val-c‖≠0 := ne_of_gt (hρ.trans_le (source_radius_bounds c hρ hρL z).1)
  have hw : L-ρ≠0 := sub_ne_zero.mpr hρL.ne'
  change z.val=c+(L-(L-ρ)*((L-‖z.val-c‖)/(L-ρ))) • (‖z.val-c‖⁻¹ • (z.val-c))
  rw [mul_div_cancel₀ _ hw,sub_sub_cancel,smul_smul,mul_inv_cancel₀ hn,one_smul]
  abel

/-- The genuine diffeomorphism from the native annulus to the actual
scalar-defined source. Its inverse is normalized direction and radial depth. -/
def sourceDiffeomorph :
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (Source c ρ L) ∞ := by
  let hg := contDiff_holeFunction c
  let hL := hρ.trans hρL
  let hhole := hole_subset_ball c hρ hρL
  let hreg := hole_regular c hρ
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  letI := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have hi : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun z : Source c ρ L => z.val) :=
    SmoothSublevel.contMDiff_sublevel_coe (SmoothHoledBall.contDiff_definingFunction hg _ _ _)
      (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg)
  have hn : ContMDiff (𝓡∂ d) 𝓘(ℝ,ℝ) ∞ (fun z : Source c ρ L => ‖z.val-c‖) := by
    intro z
    exact (contDiffAt_norm ℝ (norm_ne_zero_iff.mp
      (ne_of_gt (hρ.trans_le (source_radius_bounds c hρ hρL z).1)))).comp_contMDiffAt
      (f := fun z : Source c ρ L => z.val-c) (x := z)
      ((hi.sub contMDiff_const).contMDiffAt)
  have hd : ContMDiff (𝓡∂ d) (𝓡 (d-1)) ∞ (sourceDirection c hρ hρL) := by
    apply ContMDiff.codRestrict_sphere
    exact (hn.inv₀ (fun z => ne_of_gt (hρ.trans_le
      (source_radius_bounds c hρ hρL z).1))).smul (hi.sub contMDiff_const)
  have ht : ContMDiff (𝓡∂ d) (𝓡∂ 1) ∞ (sourceDepth c hρ hρL) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    have hs : ContMDiff (𝓡∂ d) 𝓘(ℝ,ℝ) ∞
        (fun z : Source c ρ L => (L-‖z.val-c‖)/(L-ρ)) :=
      (contMDiff_const.sub hn).div_const _
    exact ⟨hs.continuous.subtype_mk _,hs⟩
  refine { toEquiv := (sourceHomeomorph c hρ hρL).toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · intro x
    apply SmoothSublevel.contMDiffWithinAt_sublevel_of_coe
      (SmoothHoledBall.contDiff_definingFunction hg _ _ _)
      (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg)
    exact (RoundAnnulus.contMDiff_physicalMap_half d c L (L-ρ)) x
  · have hs := (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
      (hd.prodMk ht)
    convert hs using 1
    funext z
    exact sourceHomeomorph_symm_eq c hρ hρL z

@[simp] theorem sourceDiffeomorph_apply_val (x : RoundAnnulus.Source d) :
    (sourceDiffeomorph c hρ hρL x).val=RoundAnnulus.physicalMap d c L (L-ρ) x := rfl

include hρ hρL in
omit [NeZero d] in
theorem boundary_radius (z : Boundary c ρ L) : ‖z.val-c‖=ρ ∨ ‖z.val-c‖=L := by
  have h := z.property
  change (‖z.val-c‖^2-ρ^2)*(‖z.val-c‖^2-L^2)=0 at h
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (by nlinarith [norm_nonneg (z.val-c)])
  · exact Or.inr (by nlinarith [norm_nonneg (z.val-c)])

def boundaryForward (n : RoundAnnulus.Boundary d) : Boundary c ρ L :=
  ⟨RoundAnnulus.radialBoundaryMap d c L (L-ρ) n,by
    cases n with
    | inl n =>
      change (‖c+L•(n:Ambient d)-c‖^2-ρ^2)*(‖c+L•(n:Ambient d)-c‖^2-L^2)=0
      simp [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hρ.trans hρL).le,
        mem_sphere_zero_iff_norm.mp n.property]
    | inr n =>
      change (‖c+(L-(L-ρ))•(n:Ambient d)-c‖^2-ρ^2)*
        (‖c+(L-(L-ρ))•(n:Ambient d)-c‖^2-L^2)=0
      simp [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hρ.le,
        mem_sphere_zero_iff_norm.mp n.property]⟩

theorem boundaryForward_injective : Function.Injective (boundaryForward c hρ hρL) := by
  intro x y h
  apply RoundAnnulus.boundaryInclusion_injective d
  apply RoundAnnulus.physicalMap_injective d c L (L-ρ) (by linarith) (by linarith)
  have hval := congrArg Subtype.val h
  change RoundAnnulus.radialBoundaryMap d c L (L-ρ) x =
    RoundAnnulus.radialBoundaryMap d c L (L-ρ) y at hval
  simpa only [← RoundAnnulus.physicalMap_boundaryInclusion,Function.comp_apply] using hval

def boundaryDirection (z : Boundary c ρ L) : RoundBall.Boundary d :=
  sourceDirection c hρ hρL ⟨z.val,z.property.le⟩

def boundaryBackward (z : Boundary c ρ L) : RoundAnnulus.Boundary d :=
  if ‖z.val-c‖=L then Sum.inl (boundaryDirection c hρ hρL z)
    else Sum.inr (boundaryDirection c hρ hρL z)

omit [NeZero d] in
theorem boundaryForward_backward (z : Boundary c ρ L) :
    boundaryForward c hρ hρL (boundaryBackward c hρ hρL z)=z := by
  apply Subtype.ext
  have hn : ‖z.val-c‖≠0 := ne_of_gt (hρ.trans_le
    (source_radius_bounds c hρ hρL ⟨z.val,z.property.le⟩).1)
  by_cases hz : ‖z.val-c‖=L
  · change RoundAnnulus.radialBoundaryMap d c L (L-ρ) (boundaryBackward c hρ hρL z)=z.val
    rw [boundaryBackward,ite_eq_left hz]
    change c+L • (‖z.val-c‖⁻¹ • (z.val-c))=z.val
    have hc : L*‖z.val-c‖⁻¹=1 := by simpa only [hz] using mul_inv_cancel₀ hn
    rw [smul_smul,hc,one_smul]
    abel
  · have hr := (boundary_radius c hρ hρL z).resolve_right hz
    change RoundAnnulus.radialBoundaryMap d c L (L-ρ) (boundaryBackward c hρ hρL z)=z.val
    rw [boundaryBackward,ite_eq_right hz]
    change c+(L-(L-ρ)) • (‖z.val-c‖⁻¹ • (z.val-c))=z.val
    have hc : ρ*‖z.val-c‖⁻¹=1 := by simpa only [hr] using mul_inv_cancel₀ hn
    rw [sub_sub_cancel,smul_smul,hc,one_smul]
    abel

/-- The actual boundary diffeomorphism retains the two distinct components. -/
def boundaryDiffeomorph :
    letI := SmoothHoledBall.boundaryChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) (RoundAnnulus.Boundary d) (Boundary c ρ L) ∞ := by
  let hg := contDiff_holeFunction c
  let hL := hρ.trans hρL
  let hhole := hole_subset_ball c hρ hρL
  let hreg := hole_regular c hρ
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  letI := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have hi : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun z : Boundary c ρ L => z.val) :=
    SmoothLevel.contMDiff_level_coe (SmoothHoledBall.contDiff_definingFunction hg _ _ _)
      (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg)
  have hn : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (fun z : Boundary c ρ L => ‖z.val-c‖) := by
    intro z
    exact (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (ne_of_gt (hρ.trans_le
      (source_radius_bounds c hρ hρL ⟨z.val,z.property.le⟩).1)))).comp_contMDiffAt
      (f := fun z : Boundary c ρ L => z.val-c) (x := z)
      ((hi.sub contMDiff_const).contMDiffAt)
  have hd : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (boundaryDirection c hρ hρL) := by
    apply ContMDiff.codRestrict_sphere
    exact (hn.inv₀ (fun z => ne_of_gt (hρ.trans_le
      (source_radius_bounds c hρ hρL ⟨z.val,z.property.le⟩).1))).smul
        (hi.sub contMDiff_const)
  refine {
    toFun := boundaryForward c hρ hρL
    invFun := boundaryBackward c hρ hρL
    left_inv := fun n => boundaryForward_injective c hρ hρL
      (boundaryForward_backward c hρ hρL (boundaryForward c hρ hρL n))
    right_inv := boundaryForward_backward c hρ hρL
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro n
    apply SmoothLevel.contMDiffWithinAt_level_of_ambient_coe
      (SmoothHoledBall.contDiff_definingFunction hg _ _ _)
      (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg)
    exact (RoundAnnulus.contMDiff_radialBoundaryMap d c L (L-ρ)) n
  · intro z
    change ContMDiffAt (𝓡 (d-1)) (𝓡 (d-1)) ∞ (boundaryBackward c hρ hρL) z
    by_cases hz : ‖z.val-c‖=L
    · apply ((ContMDiff.inl (I := 𝓡 (d-1)) (n := ∞)).comp hd).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [SmoothHoledBall.eventually_outer hg hL hhole z
        (by simpa only [mem_sphere,dist_eq_norm] using hz)] with y hy
      change boundaryBackward c hρ hρL y = Sum.inl (boundaryDirection c hρ hρL y)
      simp only [boundaryBackward,show ‖y.val-c‖=L from by
        simpa only [mem_sphere,dist_eq_norm] using hy,ite_eq_left]
    · apply ((ContMDiff.inr (I := 𝓡 (d-1)) (n := ∞)).comp hd).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hn.continuous.continuousAt.eventually_ne hz] with y hy
      change boundaryBackward c hρ hρL y = Sum.inr (boundaryDirection c hρ hρL y)
      simp only [boundaryBackward,ite_eq_right hy]

/-- Native annulus coordinates and the constructed scalar source commute
with their literal smooth boundary inclusions. -/
def boundaryReparametrization :
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    letI := SmoothHoledBall.boundaryChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    SmoothBoundaryReparametrization (RoundAnnulus.boundary d)
      (SmoothHoledBall.immersedRegion (contDiff_holeFunction c)
        (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)).boundary := by
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
    (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_holeFunction c)
    (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
  exact {
    source := sourceDiffeomorph c hρ hρL
    boundary := boundaryDiffeomorph c hρ hρL
    commute := fun n => Subtype.ext
      (congrFun (RoundAnnulus.physicalMap_boundaryInclusion d c L (L-ρ)) n) }

@[simp] theorem boundaryDiffeomorph_apply_val (n : RoundAnnulus.Boundary d) :
    (boundaryDiffeomorph c hρ hρL n).val=RoundAnnulus.radialBoundaryMap d c L (L-ρ) n := rfl

/-- The original scalar inclusion after the source coordinate change is
exactly the native physical radial map. -/
@[simp] theorem boundaryReparametrization_source_val (x : RoundAnnulus.Source d) :
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    letI := SmoothHoledBall.boundaryChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    ((boundaryReparametrization c hρ hρL).source x).val =
      RoundAnnulus.physicalMap d c L (L-ρ) x := rfl

/-- In the opposite direction, native radial coordinates give the unchanged
physical inclusion of every point of the original scalar-defined source. -/
theorem physicalMap_sourceDiffeomorph_symm (z : Source c ρ L) :
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
      (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
    RoundAnnulus.physicalMap d c L (L-ρ) ((sourceDiffeomorph c hρ hρL).symm z)=z.val := by
  let := SmoothHoledBall.sourceChartedSpace (contDiff_holeFunction c)
    (hρ.trans hρL) (hole_subset_ball c hρ hρL) (hole_regular c hρ)
  exact congrArg Subtype.val ((sourceDiffeomorph c hρ hρL).apply_symm_apply z)

/-- The outer native boundary component corresponds exactly to the literal
outer-sphere fixed set of the scalar-defined holed ball. -/
theorem boundaryDiffeomorph_outer_preimage :
    (boundaryDiffeomorph c hρ hρL) ⁻¹'
      SmoothHoledBall.outerBoundary (holeFunction c) (ρ^2) c L =
      range (Sum.inl : RoundBall.Boundary d → RoundAnnulus.Boundary d) := by
  ext n
  cases n with
  | inl n =>
    change (dist (c+L•(n:Ambient d)) c=L) ↔ _
    simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg (hρ.trans hρL).le,
      mem_sphere_zero_iff_norm.mp n.property]
  | inr n =>
    change (dist (c+(L-(L-ρ))•(n:Ambient d)) c=L) ↔ _
    simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg hρ.le,
      mem_sphere_zero_iff_norm.mp n.property,hρL.ne]

end ExtendibilityPaper.Geometry.RoundHoledBallReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.contDiff_holeFunction,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.hole_regular,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sublevel_eq_shell,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceHomeomorph_symm_eq,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceDiffeomorph,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundary_radius,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryReparametrization_source_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.physicalMap_sourceDiffeomorph_symm,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph_outer_preimage] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
