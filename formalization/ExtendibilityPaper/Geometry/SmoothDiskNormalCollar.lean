import ExtendibilityPaper.Geometry.SmoothDiskInverse
import ExtendibilityPaper.Geometry.SmoothDiskNormalSides
import ExtendibilityPaper.Geometry.SmoothDiskNormalFootRegularity
import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth
import ExtendibilityPaper.Geometry.TameParameterSpace

/-!
# An actual inward collar for a raw smooth embedded disk

The physical normal tube is pulled back by the proved smooth inverse of the
raw disk embedding. Its inverse uses the actual smooth source foot and signed
height. The outward orientation and all side assertions are derived from the
embedded disk, rather than supplied as a collar assumption.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Metric Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}

namespace NormalCollarConstruction

abbrev depth (p : RoundBall.Boundary d × EuclideanHalfSpace 1) : ℝ := p.2.val 0

def source (d : ℕ) (R : ℝ) : Set (RoundBall.Boundary d × EuclideanHalfSpace 1) :=
  {p | depth p < R}

def target (F : SmoothDiskEmbedding d) (R : ℝ) : Set (RoundBall.Source d) :=
  {z | F.map z ∈ thickening R (range F.boundaryMap)}

variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hside : ∀ (x : RoundBall.Boundary d) (t : ℝ), |t| < R →
  (F.normalRay normal x t ∈ F.image ↔ t ≤ 0))

private def forward (p : RoundBall.Boundary d × EuclideanHalfSpace 1) : RoundBall.Source d :=
  if hp : p ∈ source d R then
    F.imageHomeomorph.symm ⟨F.normalRay normal p.1 (-depth p),
      (hside p.1 (-depth p) (by
        rw [abs_neg,abs_of_nonneg p.2.property]
        exact hp)).mpr (neg_nonpos.mpr p.2.property)⟩
  else RoundBall.boundaryInclusion d p.1

private def backward (z : RoundBall.Source d) : RoundBall.Boundary d × EuclideanHalfSpace 1 :=
  (F.normalSourceFoot normal hTube (F.map z),
    WorkingCollar.inwardHalf (-F.signedNormalHeight normal hTube (F.map z)))

private theorem forward_formula (p : RoundBall.Boundary d × EuclideanHalfSpace 1)
    (hp : p ∈ source d R) :
    F.map (forward F normal hside p) = F.boundaryMap p.1 - depth p • normal.map p.1 := by
  have he := congrArg Subtype.val (F.imageHomeomorph.apply_symm_apply
    (⟨F.normalRay normal p.1 (-depth p),
      (hside p.1 (-depth p) (by
        rw [abs_neg,abs_of_nonneg p.2.property]
        exact hp)).mpr (neg_nonpos.mpr p.2.property)⟩ : F.image))
  change F.map (F.imageHomeomorph.symm _) = F.normalRay normal p.1 (-depth p) at he
  simpa only [forward,dite_eq_left hp,normalRay,WorkingCollar.normalTube,
    neg_smul,sub_eq_add_neg,boundaryMap] using he

private theorem forward_mem_target (p : RoundBall.Boundary d × EuclideanHalfSpace 1)
    (hp : p ∈ source d R) : forward F normal hside p ∈ target F R := by
  change F.map (forward F normal hside p) ∈ thickening R (range F.boundaryMap)
  rw [forward_formula F normal hside p hp]
  apply mem_thickening_iff.mpr
  refine ⟨F.boundaryMap p.1,⟨p.1,rfl⟩,?_⟩
  rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,normal.norm_one,mul_one,
    Real.norm_eq_abs,abs_of_nonneg p.2.property]
  exact hp

include hside in
private theorem coordinate_height_nonpos (z : RoundBall.Source d) (hz : z ∈ target F R) :
    F.signedNormalHeight normal hTube (F.map z) ≤ 0 := by
  let q := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨F.map z,hz⟩
  have he : F.normalRay normal q.val.1 q.val.2 = F.map z :=
    F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨F.map z,hz⟩
  have hq := (hside q.val.1 q.val.2 (abs_lt.mpr q.property.2)).mp (by
    rw [he]
    exact ⟨z,rfl⟩)
  rwa [F.signedNormalHeight_eq_coordinate normal hTube hz]

include hside in
private theorem backward_depth (z : RoundBall.Source d) (hz : z ∈ target F R) :
    depth (backward F normal hTube z) = -F.signedNormalHeight normal hTube (F.map z) := by
  change max 0 (-F.signedNormalHeight normal hTube (F.map z)) = _
  exact max_eq_right (neg_nonneg.mpr (coordinate_height_nonpos F normal hTube hside z hz))

include hside in
private theorem backward_mem_source (z : RoundBall.Source d) (hz : z ∈ target F R) :
    backward F normal hTube z ∈ source d R := by
  change depth _ < R
  rw [backward_depth F normal hTube hside z hz,
    F.signedNormalHeight_eq_coordinate normal hTube hz]
  have hh := (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨F.map z,hz⟩).property.2.1
  linarith

private theorem forward_backward (z : RoundBall.Source d) (hz : z ∈ target F R) :
    forward F normal hside (backward F normal hTube z) = z := by
  apply F.injective
  rw [forward_formula F normal hside _ (backward_mem_source F normal hTube hside z hz),
    backward_depth F normal hTube hside z hz]
  change F.boundaryMap (F.normalSourceFoot normal hTube (F.map z)) -
    (-F.signedNormalHeight normal hTube (F.map z)) •
      normal.map (F.normalSourceFoot normal hTube (F.map z)) = F.map z
  rw [F.normalSourceFoot_eq_coordinate normal hTube hz,
    F.signedNormalHeight_eq_coordinate normal hTube hz,neg_smul,sub_neg_eq_add]
  exact F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨F.map z,hz⟩

private theorem backward_forward (p : RoundBall.Boundary d × EuclideanHalfSpace 1)
    (hp : p ∈ source d R) : backward F normal hTube (forward F normal hside p) = p := by
  have ht : |-(depth p)| < R := by
    rw [abs_neg,abs_of_nonneg p.2.property]
    exact hp
  have he : F.map (forward F normal hside p) =
      WorkingCollar.normalTube F.toImmersedRegion normal (p.1,-depth p) := by
    rw [forward_formula F normal hside p hp]
    simp only [WorkingCollar.normalTube,neg_smul,sub_eq_add_neg,boundaryMap]
  simp only [backward,he,F.normalSourceFoot_normalTube normal hTube _ _ ht,
    F.signedNormalHeight_normalTube normal hTube _ _ ht,neg_neg]
  rw [WorkingCollar.inwardHalf_of_half]

private theorem smooth_forward :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (forward F normal hside) (source d R) := by
  apply F.contMDiffOn_of_map_comp ((𝓡 (d-1)).prod (𝓡∂ 1))
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (depth (d := d)) :=
    ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
      (𝓡∂ 1).contMDiff).comp contMDiff_snd
  have hc : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p : RoundBall.Boundary d × EuclideanHalfSpace 1 =>
        F.boundaryMap p.1 - depth p • normal.map p.1) :=
    (F.boundaryMap.contMDiff.comp contMDiff_fst).sub
      (ht.smul (normal.map.contMDiff.comp contMDiff_fst))
  exact hc.contMDiffOn.congr (fun p hp => forward_formula F normal hside p hp)

variable (hc : F.toImmersedRegion.CurvatureBound normal R)

include hside hc in
private theorem smooth_backward :
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (backward F normal hTube) (target F R) := by
  have hf : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞
      (fun z : RoundBall.Source d => F.normalSourceFoot normal hTube (F.map z)) (target F R) :=
    (F.contMDiffOn_normalSourceFoot normal hTube hc).comp F.map.contMDiff.contMDiffOn
      (fun _ hz => hz)
  have ht : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞
      (fun z : RoundBall.Source d => -F.signedNormalHeight normal hTube (F.map z)) (target F R) :=
    ((F.contDiffOn_signedNormalHeight normal hTube hc).contMDiffOn.comp
      F.map.contMDiff.contMDiffOn (fun _ hz => hz)).neg
  have hh := WorkingCollar.InwardSmooth.contMDiffOn_inwardHalf.comp ht (by
    intro z hz
    exact neg_nonneg.mpr (coordinate_height_nonpos F normal hTube hside z hz))
  exact hf.prodMk hh

/-- The underlying actual source collar, with smoothness already proved. -/
def chart : OpenPartialHomeomorph
    (RoundBall.Boundary d × EuclideanHalfSpace 1) (RoundBall.Source d) where
  toFun := forward F normal hside
  invFun := backward F normal hTube
  source := source d R
  target := target F R
  map_source' := forward_mem_target F normal hside
  map_target' := backward_mem_source F normal hTube hside
  left_inv' := backward_forward F normal hTube hside
  right_inv' := forward_backward F normal hTube hside
  open_source := by
    have hh : Continuous (depth (d := d)) := by
      unfold depth
      fun_prop
    exact isOpen_lt hh continuous_const
  open_target := isOpen_thickening.preimage F.map.contMDiff.continuous
  continuousOn_toFun := (smooth_forward F normal hside).continuousOn
  continuousOn_invFun := (smooth_backward F normal hTube hside hc).continuousOn

def collar (hR : 0 < R) : F.toImmersedRegion.InnerNormalCollar normal R where
  chart := chart F normal hTube hside hc
  source_eq := rfl
  smooth := smooth_forward F normal hside
  smooth_symm := smooth_backward F normal hTube hside hc
  boundary_eq := by
    intro x
    apply F.injective
    change F.map (forward F normal hside (x,0)) = F.boundaryMap x
    rw [forward_formula F normal hside (x,0)
      (show (x,0) ∈ source d R from hR)]
    change F.boundaryMap x - (0 : ℝ) • normal.map x = F.boundaryMap x
    rw [zero_smul,sub_zero]
  normal_formula := forward_formula F normal hside

end NormalCollarConstruction

/-- A genuine smooth inward collar of the raw embedded disk, derived from
curvature and actual full normal-strip injectivity. -/
def normalCollar (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    F.toImmersedRegion.InnerNormalCollar (F.outwardNormal normal hR hTube) R :=
  NormalCollarConstruction.collar F (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube)
    (fun x _ ht => F.outwardNormal_mem_image_iff normal hR hTube x ht)
    (F.outwardNormal_curvatureBound normal hR hTube hc) hR

@[simp] theorem normalCollar_target (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    (F.normalCollar normal hR hc hTube).chart.target =
      {z : RoundBall.Source d | F.map z ∈ thickening R (range F.boundaryMap)} := rfl

/-- Its physical formula holds at every nonnegative strict inward depth,
including zero; the source point belongs to the original disk. -/
theorem normalCollar_physical (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) {t : ℝ}
    (ht : 0 ≤ t) (htR : t < R) :
    F.map ((F.normalCollar normal hR hc hTube).chart (x,WorkingCollar.inwardHalf t)) =
      F.boundaryMap x - t • (F.outwardNormal normal hR hTube).map x := by
  have hp : (x,WorkingCollar.inwardHalf t) ∈ (F.normalCollar normal hR hc hTube).chart.source := by
    rw [(F.normalCollar normal hR hc hTube).source_eq]
    change max 0 t < R
    rwa [max_eq_right ht]
  simpa only [ImmersedRegion.collarParameter,WorkingCollar.inwardHalf_coord,max_eq_right ht,
    toImmersedRegion_map,boundaryMap] using
    (F.normalCollar normal hR hc hTube).normal_formula _ hp

/-- Raw smooth disk data plus curvature and an injective full normal strip
imply the existing manuscript tameness predicate. -/
theorem isTame_of_normalTube (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) : F.toImmersedRegion.IsTame R :=
  ⟨hR,F.outwardNormal normal hR hTube,F.outwardNormal_curvatureBound normal hR hTube hc,
    ⟨F.normalCollar normal hR hc hTube⟩⟩

/-- The actual raw disk becomes a parameter-space point, with the original
map and the derived outward orientation and smooth normal collar. -/
def pointOfNormalTube (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) : TameParameterSpace.Point (RoundBall.boundary d) R where
  f := F.toImmersedRegion
  boundary_eq := rfl
  normal := F.outwardNormal normal hR hTube
  positive := hR
  curvature := F.outwardNormal_curvatureBound normal hR hTube hc
  collar_exists := ⟨F.normalCollar normal hR hc hTube⟩

@[simp] theorem pointOfNormalTube_map (hR : 0 < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) : (F.pointOfNormalTube normal hR hc hTube).f.map = F.map := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.NormalCollarConstruction.collar,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalCollar,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalCollar_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalCollar_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isTame_of_normalTube,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.pointOfNormalTube,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.pointOfNormalTube_map] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
