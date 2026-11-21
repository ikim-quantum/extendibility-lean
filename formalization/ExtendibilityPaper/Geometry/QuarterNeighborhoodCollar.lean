import ExtendibilityPaper.Geometry.QuarterNeighborhoodRegion
import ExtendibilityPaper.Geometry.SmoothDistanceNormalSides
import ExtendibilityPaper.Geometry.SmoothNormalInverse

/-!
# The actual inward collar of the quarter-neighborhood smoothing

The collar is the nonpositive half of the proved normal-coordinate tube.
Its source and target are literal open subsets, and its forward formula is
inward normal displacement. Totalizations away from these open sets are
used only for the OpenPartialHomeomorph interface.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.QuarterNeighborhood
namespace Collar

variable {d : ℕ} [NeZero d] {S : Set (Ambient d)}
  (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : Ambient d,p ∈ S ∧ dist z p = infDist z S)
  {a : ℝ} (ha : 0 < a) (haR : a ≤ R/2)

abbrev depth {N : Type*} (p : N × EuclideanHalfSpace 1) : ℝ := p.2.val 0
private theorem depth_nonneg {N : Type*} (p : N × EuclideanHalfSpace 1) : 0 ≤ depth p := p.2.property

abbrev radius (a : ℝ) : ℝ := a/4/128

private def tube :
    (Boundary S a ha × Ioo (-(radius a)) (radius a)) ≃ₜ
      thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4} :=
  smoothDistanceNormalHomeomorph hS hne R hreach (by positivity : 0 < a/4)
    (by linarith) (QuarterNeighborhood.radius a) (radius_pos ha)
    (by dsimp [QuarterNeighborhood.radius]; linarith)

omit [NeZero d] in
private theorem offset_le_iff (x : Boundary S a ha) {t : ℝ} (ht : |t| < radius a) :
    definingFunction S a ha (x.val+t • normalMap hS R hreach ha haR x) ≤ a/4 ↔ t ≤ 0 :=
  smoothDistance_normalTube_le_level_iff hS R hreach (by positivity : 0 < a/4)
    (by linarith) (QuarterNeighborhood.radius a) (radius_pos ha)
    (by dsimp [QuarterNeighborhood.radius]; linarith) x.property ht

private def basepoint : Boundary S a ha :=
  let h := nonempty_smoothDistance_level hS hne R hreach
    (QuarterNeighborhood.radius a) (radius_pos ha)
    (show 2*QuarterNeighborhood.radius a < a/4 by dsimp [QuarterNeighborhood.radius]; linarith)
    (show a/4+2*QuarterNeighborhood.radius a < R by dsimp [QuarterNeighborhood.radius]; linarith)
  ⟨h.choose,h.choose_spec⟩

def source : Set (Boundary S a ha × EuclideanHalfSpace 1) := {p | depth p < radius a}
def target : Set (Source S a ha) :=
  {z | z.val ∈ thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4}}

private def forward (p : Boundary S a ha × EuclideanHalfSpace 1) : Source S a ha :=
  if hp : p ∈ source ha then
    ⟨p.1.val-depth p • normalMap hS R hreach ha haR p.1, by
      have ht : |-(depth p)| < radius a := by
        rw [abs_neg,abs_of_nonneg (depth_nonneg p)]
        exact hp
      have hh := (offset_le_iff hS R hreach ha haR p.1 ht).mpr
        (neg_nonpos.mpr (depth_nonneg p))
      simpa only [neg_smul,sub_eq_add_neg] using hh⟩
  else ⟨p.1.val,p.1.property.le⟩

omit [NeZero d] in
private theorem inverse_height_nonpos (z : Source S a ha) (hz : z ∈ target ha) :
    ((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).2.val ≤ 0 := by
  let q := (tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩
  have he : q.1.val+q.2.val • normalMap hS R hreach ha haR q.1 = z.val :=
    congrArg Subtype.val ((tube hS hne R hreach ha haR).apply_symm_apply ⟨z.val,hz⟩)
  apply (offset_le_iff hS R hreach ha haR q.1 (abs_lt.mpr q.2.property)).mp
  rw [he]
  exact z.property

private def backward (z : Source S a ha) : Boundary S a ha × EuclideanHalfSpace 1 :=
  if hz : z ∈ target ha then
    let q := (tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩
    (q.1,⟨WithLp.toLp 2 (fun _ : Fin 1 => -q.2.val),
      neg_nonneg.mpr (inverse_height_nonpos hS hne R hreach ha haR z hz)⟩)
  else (basepoint hS hne R hreach ha haR,0)

omit [NeZero d] in
private theorem forward_formula (p : Boundary S a ha × EuclideanHalfSpace 1) (hp : p ∈ source ha) :
    (forward hS R hreach ha haR p).val =
      p.1.val-depth p • normalMap hS R hreach ha haR p.1 := by
  simp only [forward,dite_eq_left hp]

private theorem backward_formula (z : Source S a ha) (hz : z ∈ target ha) :
    (backward hS hne R hreach ha haR z).1 =
      ((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).1 ∧
    depth (backward hS hne R hreach ha haR z) =
      -((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).2.val := by
  simp [backward,hz,depth]

omit [NeZero d] in
include hne in
private theorem forward_mem_target (p : Boundary S a ha × EuclideanHalfSpace 1) (hp : p ∈ source ha) :
    forward hS R hreach ha haR p ∈ target ha := by
  have ht : -(depth p) ∈ Ioo (-(radius a)) (radius a) :=
    ⟨by exact neg_lt_neg hp,by have := depth_nonneg p; dsimp [radius]; linarith⟩
  have h := (tube hS hne R hreach ha haR (p.1,⟨-(depth p),ht⟩)).property
  change (forward hS R hreach ha haR p).val ∈
    thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4}
  rw [forward_formula hS R hreach ha haR p hp]
  change p.1.val+(-(depth p)) • normalMap hS R hreach ha haR p.1 ∈
    thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4} at h
  simpa only [neg_smul,sub_eq_add_neg] using h

private theorem backward_mem_source (z : Source S a ha) (hz : z ∈ target ha) :
    backward hS hne R hreach ha haR z ∈ source ha := by
  change depth _ < radius a
  rw [(backward_formula hS hne R hreach ha haR z hz).2]
  have h := ((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).2.property.1
  linarith

private theorem forward_backward (z : Source S a ha) (hz : z ∈ target ha) :
    forward hS R hreach ha haR (backward hS hne R hreach ha haR z) = z := by
  apply Subtype.ext
  rw [forward_formula hS R hreach ha haR _ (backward_mem_source hS hne R hreach ha haR z hz)]
  rw [(backward_formula hS hne R hreach ha haR z hz).1,
    (backward_formula hS hne R hreach ha haR z hz).2,neg_smul,sub_neg_eq_add]
  exact congrArg Subtype.val ((tube hS hne R hreach ha haR).apply_symm_apply ⟨z.val,hz⟩)

private theorem backward_forward (p : Boundary S a ha × EuclideanHalfSpace 1) (hp : p ∈ source ha) :
    backward hS hne R hreach ha haR (forward hS R hreach ha haR p) = p := by
  have ht : -(depth p) ∈ Ioo (-(radius a)) (radius a) :=
    ⟨neg_lt_neg hp,by have := depth_nonneg p; dsimp [radius]; linarith⟩
  let q : Boundary S a ha × Ioo (-(radius a)) (radius a) := (p.1,⟨-(depth p),ht⟩)
  have he : (⟨(forward hS R hreach ha haR p).val,forward_mem_target hS hne R hreach ha haR p hp⟩ :
      thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4}) =
      tube hS hne R hreach ha haR q := by
    apply Subtype.ext
    rw [forward_formula hS R hreach ha haR p hp]
    change _ = p.1.val+(-(depth p)) • normalMap hS R hreach ha haR p.1
    rw [neg_smul,sub_eq_add_neg]
  have hfb := backward_formula hS hne R hreach ha haR _
    (forward_mem_target hS hne R hreach ha haR p hp)
  rw [he,Homeomorph.symm_apply_apply] at hfb
  apply Prod.ext
  · exact hfb.1
  · apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change depth (backward hS hne R hreach ha haR (forward hS R hreach ha haR p)) = depth p
    simpa only [q,neg_neg] using hfb.2

private def coordinates (z : Ambient d) : Ambient d × ℝ :=
  SmoothLevel.nearestNormalCoordinates
    (isCompact_smoothDistance_level hS hne (QuarterNeighborhood.radius a) (radius_pos ha) (a/4))
    (radius a) z

omit [NeZero d] in
private theorem coordinates_eq (z : Source S a ha) (hz : z ∈ target ha) :
    coordinates hS hne ha z.val =
      (((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).1.val,
        ((tube hS hne R hreach ha haR).symm ⟨z.val,hz⟩).2.val) := by
  simp only [coordinates,SmoothLevel.nearestNormalCoordinates,
    NearestPoint.extension_of_mem _ hz]
  rfl

omit [NeZero d] in
include R hreach haR in
private theorem contDiffOn_coordinates :
    ContDiffOn ℝ ∞ (coordinates hS hne ha)
      (thickening (radius a) {x : Ambient d | definingFunction S a ha x = a/4}) := by
  apply SmoothLevel.contDiffOn_nearestNormalCoordinates (contDiff_definingFunction S a ha)
    (isCompact_smoothDistance_level hS hne (QuarterNeighborhood.radius a) (radius_pos ha) (a/4))
    (fun x hx => boundary_regular hS R hreach ha haR ⟨x,hx⟩)
    (smoothDistanceLevel_normalMap_injOn hS R hreach (by positivity : 0 < a/4)
      (by linarith) (QuarterNeighborhood.radius a) (radius_pos ha)
      (by dsimp [QuarterNeighborhood.radius]; linarith))
  intro x hx
  have hb := (smoothDistance_level_regular hS R hreach (by positivity : 0 < a/4)
    (by linarith) (QuarterNeighborhood.radius a) (radius_pos ha)
    (by dsimp [QuarterNeighborhood.radius]; linarith) hx).2.2
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ radius a)
  have he : radius a*(32/(a/4)) = (1/4 : ℝ) := by dsimp [radius]; field_simp; ring
  rw [he] at hh
  exact hh.trans (by norm_num)

private theorem smooth_forward :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (forward hS R hreach ha haR) (source ha) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (depth : Boundary S a ha × EuclideanHalfSpace 1 → ℝ) :=
    ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
      (𝓡∂ 1).contMDiff).comp contMDiff_snd
  have hf : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p : Boundary S a ha × EuclideanHalfSpace 1 =>
        p.1.val-depth p • normalMap hS R hreach ha haR p.1) :=
    ((boundaryMap hS R hreach ha haR).contMDiff.comp contMDiff_fst).sub
      (ht.smul ((normalMap hS R hreach ha haR).contMDiff.comp contMDiff_fst))
  have hco : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p => (forward hS R hreach ha haR p).val) (source ha) :=
    hf.contMDiffOn.congr (fun p hp => forward_formula hS R hreach ha haR p hp)
  intro p hp
  exact SmoothSublevel.contMDiffWithinAt_sublevel_of_coe (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR) (hco p hp)

private theorem smooth_backward :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (backward hS hne R hreach ha haR) (target ha) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  have hcoe : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun z : Source S a ha => z.val) :=
    SmoothSublevel.contMDiff_sublevel_coe (contDiff_definingFunction S a ha)
      (boundary_regular hS R hreach ha haR)
  have hc : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) ∞
      (fun z : Source S a ha => coordinates hS hne ha z.val) (target ha) :=
    (contDiffOn_coordinates hS hne R hreach ha haR).contMDiffOn.comp
      hcoe.contMDiffOn (fun _ hz => hz)
  have hfst : ContMDiffOn (𝓡∂ d) (𝓡 d) ∞
      (fun z : Source S a ha => (backward hS hne R hreach ha haR z).1.val) (target ha) := by
    apply ((ContinuousLinearMap.fst ℝ (Ambient d) ℝ).contDiff.contMDiff.comp_contMDiffOn hc).congr
    intro z hz
    change (backward hS hne R hreach ha haR z).1.val = (coordinates hS hne ha z.val).1
    rw [(backward_formula hS hne R hreach ha haR z hz).1]
    exact (congrArg Prod.fst (coordinates_eq hS hne R hreach ha haR z hz)).symm
  have hboundary : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞
      (fun z : Source S a ha => (backward hS hne R hreach ha haR z).1) (target ha) := by
    intro z hz
    exact SmoothLevel.contMDiffWithinAt_level_of_coe (contDiff_definingFunction S a ha)
      (boundary_regular hS R hreach ha haR) (hfst z hz)
  have hscalar : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞
      (fun z : Source S a ha => depth (backward hS hne R hreach ha haR z)) (target ha) := by
    apply ((ContinuousLinearMap.snd ℝ (Ambient d) ℝ).contDiff.contMDiff.comp_contMDiffOn hc).neg.congr
    intro z hz
    change depth (backward hS hne R hreach ha haR z) = -(coordinates hS hne ha z.val).2
    rw [(backward_formula hS hne R hreach ha haR z hz).2]
    exact congrArg Neg.neg (congrArg Prod.snd (coordinates_eq hS hne R hreach ha haR z hz)).symm
  have hpi : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,Fin 1 → ℝ) ∞
      (fun z : Source S a ha => fun _ : Fin 1 => depth (backward hS hne R hreach ha haR z))
      (target ha) := contMDiffOn_pi_space.mpr (fun _ => hscalar)
  have hvec : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z : Source S a ha => WithLp.toLp 2
        (fun _ : Fin 1 => depth (backward hS hne R hreach ha haR z))) (target ha) :=
    PiLp.contDiff_toLp.contMDiff.comp_contMDiffOn hpi
  have hvec' : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z : Source S a ha => (backward hS hne R hreach ha haR z).2.val) (target ha) := by
    apply hvec.congr
    intro z _
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hhalf := (𝓡∂ 1).contMDiffOn_symm.comp hvec'
    (fun z _ => ⟨(backward hS hne R hreach ha haR z).2,rfl⟩)
  apply hboundary.prodMk
  convert hhalf using 1
  funext z
  exact ((𝓡∂ 1).left_inv ((backward hS hne R hreach ha haR z).2)).symm

/-- The genuine open partial homeomorphism for the inward normal collar. -/
def chart : OpenPartialHomeomorph (Boundary S a ha × EuclideanHalfSpace 1) (Source S a ha) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  refine {
    toFun := forward hS R hreach ha haR
    invFun := backward hS hne R hreach ha haR
    source := source ha
    target := target ha
    map_source' := forward_mem_target hS hne R hreach ha haR
    map_target' := backward_mem_source hS hne R hreach ha haR
    left_inv' := backward_forward hS hne R hreach ha haR
    right_inv' := forward_backward hS hne R hreach ha haR
    open_source := ?_
    open_target := isOpen_thickening.preimage continuous_subtype_val
    continuousOn_toFun := (smooth_forward hS R hreach ha haR).continuousOn
    continuousOn_invFun := (smooth_backward hS hne R hreach ha haR).continuousOn }
  have hd : Continuous (depth : Boundary S a ha × EuclideanHalfSpace 1 → ℝ) := by
    unfold depth
    fun_prop
  exact isOpen_lt hd continuous_const


end Collar
variable {d : ℕ} [NeZero d] {S : Set (Ambient d)}
  (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : Ambient d,p ∈ S ∧ dist z p = infDist z S)
  {a : ℝ} (ha : 0 < a) (haR : a ≤ R/2)

/-- The actual smooth inward collar of the constructed quarter-neighborhood
region has depth `a / 512`. -/
def collar :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    (immersion hS R hreach ha haR).InnerNormalCollar
      (unitNormal hS R hreach ha haR) (a/512) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  refine {
    chart := Collar.chart hS hne R hreach ha haR
    source_eq := ?_
    smooth := Collar.smooth_forward hS R hreach ha haR
    smooth_symm := Collar.smooth_backward hS hne R hreach ha haR
    boundary_eq := ?_
    normal_formula := ?_ }
  · change {p | Collar.depth p < a/4/128} = {p | ImmersedRegion.collarParameter p < a/512}
    rw [show a/4/128 = a/512 by ring]
    rfl
  · intro x
    apply Subtype.ext
    change (Collar.forward hS R hreach ha haR (x,0)).val = x.val
    rw [Collar.forward_formula hS R hreach ha haR (x,0)
      (show (x,0) ∈ Collar.source ha from by change (0:ℝ)<a/4/128; positivity)]
    change x.val-(0:ℝ) • normalMap hS R hreach ha haR x = x.val
    rw [zero_smul,sub_zero]
  · intro p hp
    change (Collar.forward hS R hreach ha haR p).val =
      p.1.val-Collar.depth p • normalMap hS R hreach ha haR p.1
    exact Collar.forward_formula hS R hreach ha haR p hp

include hne in
/-- Tameness now follows from an actual smooth collar and the previously
proved curvature bound, rather than from a collar-existence hypothesis. -/
theorem immersion_isTame :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    (immersion hS R hreach ha haR).IsTame (a/512) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  refine ⟨by positivity,unitNormal hS R hreach ha haR,?_,⟨collar hS hne R hreach ha haR⟩⟩
  exact (immersion_curvature hS R hreach ha haR).mono (by linarith)

open Lean Elab Command in
run_cmd do
  for decl in #[``Collar.chart, ``collar, ``immersion_isTame] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.QuarterNeighborhood
