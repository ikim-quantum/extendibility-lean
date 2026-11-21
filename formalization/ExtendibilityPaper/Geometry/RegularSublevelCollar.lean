import ExtendibilityPaper.Geometry.SmoothSublevelManifold
import ExtendibilityPaper.Geometry.SmoothLevelTangentRange
import ExtendibilityPaper.Geometry.SmoothNormalInverseShape
import ExtendibilityPaper.Geometry.RegularLevelNormalSides
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Genuine inward collars of regular closed sublevels

Compactness, regularity, actual normal-strip injectivity and the tangential
shape bound construct the smooth inward collar. No collar, inverse smoothness,
or sublevel-side certificate is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothSublevel

variable {d : ℕ} [NeZero d] {f : Ambient d → ℝ} {a : ℝ}
  (hf : ContDiff ℝ ∞ f)
  (hreg : ∀ x : {z : Ambient d | f z=a}, 0 < ‖fderiv ℝ f x.val‖)

/-- The actual normalized-gradient unit normal of the constructed sublevel. -/
def unitNormal :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    (immersedRegion hf hreg).UnitNormal := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  refine {
    map := SmoothLevel.levelNormalMap hf hreg
    norm_one := fun x => SmoothLevel.norm_normal f (hreg x)
    orthogonal := ?_ }
  intro x v
  exact SmoothLevel.level_normal_orthogonal hf hreg x v

namespace RegularCollar

abbrev Level (f : Ambient d → ℝ) (a : ℝ) : Type := {x : Ambient d | f x=a}
abbrev Region (f : Ambient d → ℝ) (a : ℝ) : Type := {x : Ambient d | f x≤a}

variable (hK : IsCompact {x : Ambient d | f x=a})
  (hne : {x : Ambient d | f x=a}.Nonempty) {r : ℝ} (hr : 0 < r)
  (hinj : InjOn (NormalTube.normalMap
    (Subtype.val : {x : Ambient d // f x=a} → Ambient d)
    (fun x => SmoothLevel.normal f x.val)) (univ ×ˢ Ioo (-r) r))
  (hshape : ∀ x, f x=a → ∀ v, fderiv ℝ f x v=0 →
    r*‖fderiv ℝ (SmoothLevel.normal f) x v‖ ≤ ‖v‖)

abbrev depth {N : Type*} (p : N × EuclideanHalfSpace 1) : ℝ := p.2.val 0
private theorem depth_nonneg {N : Type*} (p : N × EuclideanHalfSpace 1) : 0 ≤ depth p := p.2.property


private def tube : (Level f a × Ioo (-r) r) ≃ₜ thickening r {x : Ambient d | f x=a} :=
  SmoothLevel.compactLevelNormalHomeomorph hf hK (fun x hx => hreg ⟨x,hx⟩) hinj

omit [NeZero d] in
include hr hinj in
private theorem offset_le_iff (x : Level f a) {t : ℝ} (ht : |t| < r) :
    f (x.val+t • SmoothLevel.levelNormalMap hf hreg x) ≤ a ↔ t ≤ 0 :=
  SmoothLevel.normal_offset_le_iff hf hreg hr hinj x t ht

private def basepoint : Level f a := ⟨hne.choose,hne.choose_spec⟩

def source (a r : ℝ) : Set (Level f a × EuclideanHalfSpace 1) := {p | depth p < r}
def target (a r : ℝ) : Set (Region f a) :=
  {z | z.val ∈ thickening (r) {x : Ambient d | f x = a}}

private def forward (p : Level f a × EuclideanHalfSpace 1) : Region f a :=
  if hp : p ∈ source (f := f) a r then
    ⟨p.1.val-depth p • SmoothLevel.levelNormalMap hf hreg p.1, by
      have ht : |-(depth p)| < r := by
        rw [abs_neg,abs_of_nonneg (depth_nonneg p)]
        exact hp
      have hh := (offset_le_iff hf hreg hr hinj p.1 ht).mpr
        (neg_nonpos.mpr (depth_nonneg p))
      change f (p.1.val-depth p • SmoothLevel.levelNormalMap hf hreg p.1) ≤ a
      simpa only [neg_smul,sub_eq_add_neg] using hh⟩
  else ⟨p.1.val,p.1.property.le⟩

omit [NeZero d] in
include hr in
private theorem inverse_height_nonpos (z : Region f a) (hz : z ∈ target (f := f) a r) :
    ((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).2.val ≤ 0 := by
  let q := (tube hf hreg hK hinj).symm ⟨z.val,hz⟩
  have he : q.1.val+q.2.val • SmoothLevel.levelNormalMap hf hreg q.1 = z.val :=
    congrArg Subtype.val ((tube hf hreg hK hinj).apply_symm_apply ⟨z.val,hz⟩)
  apply (offset_le_iff hf hreg hr hinj q.1 (abs_lt.mpr q.2.property)).mp
  rw [he]
  exact z.property

private def backward (z : Region f a) : Level f a × EuclideanHalfSpace 1 :=
  if hz : z ∈ target (f := f) a r then
    let q := (tube hf hreg hK hinj).symm ⟨z.val,hz⟩
    (q.1,⟨WithLp.toLp 2 (fun _ : Fin 1 => -q.2.val),
      neg_nonneg.mpr (inverse_height_nonpos hf hreg hK hr hinj z hz)⟩)
  else (basepoint hne,0)

omit [NeZero d] in
private theorem forward_formula (p : Level f a × EuclideanHalfSpace 1) (hp : p ∈ source (f := f) a r) :
    (forward hf hreg hr hinj p).val =
      p.1.val-depth p • SmoothLevel.levelNormalMap hf hreg p.1 := by
  simp only [forward,dite_eq_left hp]

omit [NeZero d] in
private theorem backward_formula (z : Region f a) (hz : z ∈ target (f := f) a r) :
    (backward hf hreg hK hne hr hinj z).1 =
      ((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).1 ∧
    depth (backward hf hreg hK hne hr hinj z) =
      -((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).2.val := by
  simp [backward,hz,depth]

omit [NeZero d] in
include hK in
private theorem forward_mem_target (p : Level f a × EuclideanHalfSpace 1) (hp : p ∈ source (f := f) a r) :
    forward hf hreg hr hinj p ∈ target (f := f) a r := by
  have ht : -(depth p) ∈ Ioo (-(r)) (r) :=
    ⟨by exact neg_lt_neg hp,by have := depth_nonneg p; linarith⟩
  have h := (tube hf hreg hK hinj (p.1,⟨-(depth p),ht⟩)).property
  change (forward hf hreg hr hinj p).val ∈
    thickening (r) {x : Ambient d | f x = a}
  rw [forward_formula hf hreg hr hinj p hp]
  change p.1.val+(-(depth p)) • SmoothLevel.levelNormalMap hf hreg p.1 ∈
    thickening (r) {x : Ambient d | f x = a} at h
  simpa only [neg_smul,sub_eq_add_neg] using h

omit [NeZero d] in
private theorem backward_mem_source (z : Region f a) (hz : z ∈ target (f := f) a r) :
    backward hf hreg hK hne hr hinj z ∈ source (f := f) a r := by
  change depth _ < r
  rw [(backward_formula hf hreg hK hne hr hinj z hz).2]
  have h := ((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).2.property.1
  linarith

omit [NeZero d] in
private theorem forward_backward (z : Region f a) (hz : z ∈ target (f := f) a r) :
    forward hf hreg hr hinj (backward hf hreg hK hne hr hinj z) = z := by
  apply Subtype.ext
  rw [forward_formula hf hreg hr hinj _ (backward_mem_source hf hreg hK hne hr hinj z hz)]
  rw [(backward_formula hf hreg hK hne hr hinj z hz).1,
    (backward_formula hf hreg hK hne hr hinj z hz).2,neg_smul,sub_neg_eq_add]
  exact congrArg Subtype.val ((tube hf hreg hK hinj).apply_symm_apply ⟨z.val,hz⟩)

omit [NeZero d] in
private theorem backward_forward (p : Level f a × EuclideanHalfSpace 1) (hp : p ∈ source (f := f) a r) :
    backward hf hreg hK hne hr hinj (forward hf hreg hr hinj p) = p := by
  have ht : -(depth p) ∈ Ioo (-(r)) (r) :=
    ⟨neg_lt_neg hp,by have := depth_nonneg p; linarith⟩
  let q : Level f a × Ioo (-(r)) (r) := (p.1,⟨-(depth p),ht⟩)
  have he : (⟨(forward hf hreg hr hinj p).val,forward_mem_target hf hreg hK hr hinj p hp⟩ :
      thickening (r) {x : Ambient d | f x = a}) =
      tube hf hreg hK hinj q := by
    apply Subtype.ext
    rw [forward_formula hf hreg hr hinj p hp]
    change _ = p.1.val+(-(depth p)) • SmoothLevel.levelNormalMap hf hreg p.1
    rw [neg_smul,sub_eq_add_neg]
  have hfb := backward_formula hf hreg hK hne hr hinj _
    (forward_mem_target hf hreg hK hr hinj p hp)
  rw [he,Homeomorph.symm_apply_apply] at hfb
  apply Prod.ext
  · exact hfb.1
  · apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change depth (backward hf hreg hK hne hr hinj (forward hf hreg hr hinj p)) = depth p
    simpa only [q,neg_neg] using hfb.2

private def coordinates (hK : IsCompact {x : Ambient d | f x=a}) (r : ℝ) (z : Ambient d) :
    Ambient d × ℝ := SmoothLevel.nearestNormalCoordinates hK r z

omit [NeZero d] in
private theorem coordinates_eq (z : Region f a) (hz : z ∈ target (f := f) a r) :
    coordinates hK r z.val =
      (((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).1.val,
        ((tube hf hreg hK hinj).symm ⟨z.val,hz⟩).2.val) := by
  simp only [coordinates,SmoothLevel.nearestNormalCoordinates,
    NearestPoint.extension_of_mem _ hz]
  rfl

omit [NeZero d] in
include hf hreg hinj hshape in
private theorem contDiffOn_coordinates :
    ContDiffOn ℝ ∞ (coordinates hK r) (thickening r {x : Ambient d | f x=a}) :=
  SmoothLevel.contDiffOn_nearestNormalCoordinates_of_shape hf hK
    (fun x hx => hreg ⟨x,hx⟩) hinj hshape

private theorem smooth_forward :
    letI : ChartedSpace (EuclideanHalfSpace d) (Region f a) := sublevelChartedSpace hf hreg
    letI : ChartedSpace (Ambient (d-1)) (Level f a) := SmoothLevel.levelChartedSpace hf hreg
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (forward hf hreg hr hinj) (source (f := f) a r) := by
  let : ChartedSpace (EuclideanHalfSpace d) (Region f a) := sublevelChartedSpace hf hreg
  let : ChartedSpace (Ambient (d-1)) (Level f a) := SmoothLevel.levelChartedSpace hf hreg
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (depth : Level f a × EuclideanHalfSpace 1 → ℝ) :=
    ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
      (𝓡∂ 1).contMDiff).comp contMDiff_snd
  have hphysical : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p : Level f a × EuclideanHalfSpace 1 =>
        p.1.val-depth p • SmoothLevel.levelNormalMap hf hreg p.1) :=
    ((SmoothLevel.contMDiff_level_coe hf hreg).comp contMDiff_fst).sub
      (ht.smul ((SmoothLevel.levelNormalMap hf hreg).contMDiff.comp contMDiff_fst))
  have hco : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p => (forward hf hreg hr hinj p).val) (source (f := f) a r) :=
    hphysical.contMDiffOn.congr (fun p hp => forward_formula hf hreg hr hinj p hp)
  intro p hp
  exact SmoothSublevel.contMDiffWithinAt_sublevel_of_coe hf
    hreg (hco p hp)

include hshape in
private theorem smooth_backward :
    letI : ChartedSpace (EuclideanHalfSpace d) (Region f a) := sublevelChartedSpace hf hreg
    letI : ChartedSpace (Ambient (d-1)) (Level f a) := SmoothLevel.levelChartedSpace hf hreg
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (backward hf hreg hK hne hr hinj) (target (f := f) a r) := by
  let : ChartedSpace (EuclideanHalfSpace d) (Region f a) := sublevelChartedSpace hf hreg
  let : ChartedSpace (Ambient (d-1)) (Level f a) := SmoothLevel.levelChartedSpace hf hreg
  have hcoe : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun z : Region f a => z.val) :=
    SmoothSublevel.contMDiff_sublevel_coe hf
      hreg
  have hc : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,Ambient d × ℝ) ∞
      (fun z : Region f a => coordinates hK r z.val) (target (f := f) a r) :=
    (contDiffOn_coordinates hf hreg hK hinj hshape).contMDiffOn.comp
      hcoe.contMDiffOn (fun _ hz => hz)
  have hfst : ContMDiffOn (𝓡∂ d) (𝓡 d) ∞
      (fun z : Region f a => (backward hf hreg hK hne hr hinj z).1.val) (target (f := f) a r) := by
    apply ((ContinuousLinearMap.fst ℝ (Ambient d) ℝ).contDiff.contMDiff.comp_contMDiffOn hc).congr
    intro z hz
    change (backward hf hreg hK hne hr hinj z).1.val = (coordinates hK r z.val).1
    rw [(backward_formula hf hreg hK hne hr hinj z hz).1]
    exact (congrArg Prod.fst (coordinates_eq hf hreg hK hinj z hz)).symm
  have hboundary : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞
      (fun z : Region f a => (backward hf hreg hK hne hr hinj z).1) (target (f := f) a r) := by
    intro z hz
    exact SmoothLevel.contMDiffWithinAt_level_of_coe hf
      hreg (hfst z hz)
  have hscalar : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞
      (fun z : Region f a => depth (backward hf hreg hK hne hr hinj z)) (target (f := f) a r) := by
    apply ((ContinuousLinearMap.snd ℝ (Ambient d) ℝ).contDiff.contMDiff.comp_contMDiffOn hc).neg.congr
    intro z hz
    change depth (backward hf hreg hK hne hr hinj z) = -(coordinates hK r z.val).2
    rw [(backward_formula hf hreg hK hne hr hinj z hz).2]
    exact congrArg Neg.neg (congrArg Prod.snd (coordinates_eq hf hreg hK hinj z hz)).symm
  have hpi : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,Fin 1 → ℝ) ∞
      (fun z : Region f a => fun _ : Fin 1 => depth (backward hf hreg hK hne hr hinj z))
      (target (f := f) a r) := contMDiffOn_pi_space.mpr (fun _ => hscalar)
  have hvec : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z : Region f a => WithLp.toLp 2
        (fun _ : Fin 1 => depth (backward hf hreg hK hne hr hinj z))) (target (f := f) a r) :=
    PiLp.contDiff_toLp.contMDiff.comp_contMDiffOn hpi
  have hvec' : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z : Region f a => (backward hf hreg hK hne hr hinj z).2.val) (target (f := f) a r) := by
    apply hvec.congr
    intro z _
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hhalf := (𝓡∂ 1).contMDiffOn_symm.comp hvec'
    (fun z _ => ⟨(backward hf hreg hK hne hr hinj z).2,rfl⟩)
  apply hboundary.prodMk
  convert hhalf using 1
  funext z
  exact ((𝓡∂ 1).left_inv ((backward hf hreg hK hne hr hinj z).2)).symm

/-- The genuine open partial homeomorphism for the inward normal collar. -/
def chart : OpenPartialHomeomorph (Level f a × EuclideanHalfSpace 1) (Region f a) := by
  let : ChartedSpace (EuclideanHalfSpace d) (Region f a) := sublevelChartedSpace hf hreg
  let : ChartedSpace (Ambient (d-1)) (Level f a) := SmoothLevel.levelChartedSpace hf hreg
  refine {
    toFun := forward hf hreg hr hinj
    invFun := backward hf hreg hK hne hr hinj
    source := source (f := f) a r
    target := target (f := f) a r
    map_source' := forward_mem_target hf hreg hK hr hinj
    map_target' := backward_mem_source hf hreg hK hne hr hinj
    left_inv' := backward_forward hf hreg hK hne hr hinj
    right_inv' := forward_backward hf hreg hK hne hr hinj
    open_source := ?_
    open_target := isOpen_thickening.preimage continuous_subtype_val
    continuousOn_toFun := (smooth_forward hf hreg hr hinj).continuousOn
    continuousOn_invFun := (smooth_backward hf hreg hK hne hr hinj hshape).continuousOn }
  have hd : Continuous (depth : Level f a × EuclideanHalfSpace 1 → ℝ) := by
    unfold depth
    fun_prop
  exact isOpen_lt hd continuous_const


end RegularCollar
variable (hK : IsCompact {x : Ambient d | f x=a})
  (hne : {x : Ambient d | f x=a}.Nonempty) {r : ℝ} (hr : 0 < r)
  (hinj : InjOn (NormalTube.normalMap
    (Subtype.val : {x : Ambient d // f x=a} → Ambient d)
    (fun x => SmoothLevel.normal f x.val)) (univ ×ˢ Ioo (-r) r))
  (hshape : ∀ x, f x=a → ∀ v, fderiv ℝ f x v=0 →
    r*‖fderiv ℝ (SmoothLevel.normal f) x v‖ ≤ ‖v‖)

/-- The actual inward collar of a compact regular level with an injective
normal strip and its tangential curvature bound. -/
def normalCollar :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    (immersedRegion hf hreg).InnerNormalCollar (unitNormal hf hreg) r := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  refine {
    chart := RegularCollar.chart hf hreg hK hne hr hinj hshape
    source_eq := rfl
    smooth := RegularCollar.smooth_forward hf hreg hr hinj
    smooth_symm := RegularCollar.smooth_backward hf hreg hK hne hr hinj hshape
    boundary_eq := ?_
    normal_formula := ?_ }
  · intro x
    apply Subtype.ext
    change (RegularCollar.forward hf hreg hr hinj (x,0)).val = x.val
    rw [RegularCollar.forward_formula hf hreg hr hinj (x,0)
      (show (x,0) ∈ RegularCollar.source (f := f) a r from hr)]
    change x.val-(0:ℝ) • SmoothLevel.levelNormalMap hf hreg x = x.val
    rw [zero_smul,sub_zero]
  · intro p hp
    exact RegularCollar.forward_formula hf hreg hr hinj p hp

include hshape in
/-- Tangential ambient derivative bounds yield the intrinsic curvature bound
on the actual scalar-level atlas. -/
theorem curvature_of_tangential_bound :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    (immersedRegion hf hreg).CurvatureBound (unitNormal hf hreg) r := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  intro x v
  change r * @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d)
    (fun z : {z : Ambient d | f z=a} => SmoothLevel.normal f z.val) x v) ≤
    @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z=a} => z.val) x v)
  rw [SmoothLevel.mfderiv_level_normal hf hreg]
  exact hshape x.val x.property _ (SmoothLevel.level_coe_derivative_kernel hf hreg x v)

include hK hne hr hinj hshape in
/-- Tameness of the actual closed sublevel follows from the proved collar
construction and the supplied genuine differential and tube bounds. -/
theorem isTame_of_normal_tube :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    (immersedRegion hf hreg).IsTame r := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  exact ⟨hr,unitNormal hf hreg,curvature_of_tangential_bound hf hreg hshape,
    ⟨normalCollar hf hreg hK hne hr hinj hshape⟩⟩

/-- Intrinsic curvature can be supplied directly: the actual level tangent
range theorem discharges the ambient tangential derivative hypothesis. -/
def normalCollar_of_curvature
    (hc : letI := sublevelChartedSpace hf hreg
      letI := SmoothLevel.levelChartedSpace hf hreg
      (immersedRegion hf hreg).CurvatureBound (unitNormal hf hreg) r) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    (immersedRegion hf hreg).InnerNormalCollar (unitNormal hf hreg) r := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  apply normalCollar hf hreg hK hne hr hinj
  intro x hx v hv
  exact SmoothLevel.ambient_shape_bound_of_intrinsic hf hreg ⟨x,hx⟩ r (hc ⟨x,hx⟩) v hv

open Lean Elab Command in
run_cmd do
  for decl in #[``unitNormal, ``RegularCollar.chart, ``normalCollar,
      ``curvature_of_tangential_bound, ``isTame_of_normal_tube, ``normalCollar_of_curvature] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothSublevel
