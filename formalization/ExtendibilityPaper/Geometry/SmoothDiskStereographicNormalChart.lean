import ExtendibilityPaper.Geometry.RoundHemisphereStereographic
import ExtendibilityPaper.Geometry.WorkingCollarLocal
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Actual smooth normal coordinates over a stereographic sphere chart

The coordinate map uses the raw embedded disk and its actual unit normal.
Curvature makes its derivative invertible throughout the strict normal strip.
Global normal-tube injectivity then supplies one smooth inverse on the literal
image of that strip. No identification with a metric patch neighborhood is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The actual unit normal pulled back by the global rational sphere chart. -/
def stereographicNormal (v : normalHyperplane n) : Ambient d :=
  normal.map (inverseStereoSphere n hn v)

/-- Actual physical signed normal coordinates over the stereographic chart. -/
def stereographicNormalMap (p : normalHyperplane n × ℝ) : Ambient d :=
  F.stereographicBoundaryParam n hn p.1 + p.2 • F.stereographicNormal normal n hn p.1

theorem contDiff_stereographicNormal : ContDiff ℝ ∞ (F.stereographicNormal normal n hn) := by
  exact contMDiff_iff_contDiff.mp
    (normal.map.contMDiff.comp (contMDiff_inverseStereoSphere n hn))

theorem contDiff_stereographicNormalMap :
    ContDiff ℝ ∞ (F.stereographicNormalMap normal n hn) :=
  ((F.contDiff_stereographicBoundaryParam n hn).comp contDiff_fst).add
    (contDiff_snd.smul ((F.contDiff_stereographicNormal normal n hn).comp contDiff_fst))

@[simp] theorem norm_stereographicNormal (v : normalHyperplane n) :
    ‖F.stereographicNormal normal n hn v‖ = 1 := normal.norm_one _

@[simp] theorem stereographicNormalMap_eq_normalTube (p : normalHyperplane n × ℝ) :
    F.stereographicNormalMap normal n hn p =
      WorkingCollar.normalTube F.toImmersedRegion normal
        (inverseStereoSphere n hn p.1,p.2) := rfl

private def chartTangent (v : normalHyperplane n) : normalHyperplane n →L[ℝ]
    TangentSpace (𝓡 (d-1)) (inverseStereoSphere n hn v) :=
  mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 (d-1)) (inverseStereoSphere n hn) v

private theorem boundaryParam_hasFDerivAt (v : normalHyperplane n) :
    HasFDerivAt (F.stereographicBoundaryParam n hn)
      ((F.toImmersedRegion.boundaryDerivative (inverseStereoSphere n hn v)).comp
        (chartTangent n hn v)) v := by
  have hD := ((contMDiff_inverseStereoSphere n hn).mdifferentiableAt (x := v)
    (by simp)).hasMFDerivAt
  have hF := (F.boundaryMap.contMDiff.mdifferentiableAt
    (x := inverseStereoSphere n hn v) (by simp)).hasMFDerivAt
  exact (hF.comp v hD).hasFDerivAt

private theorem normalParam_hasFDerivAt (v : normalHyperplane n) :
    HasFDerivAt (F.stereographicNormal normal n hn)
      ((normal.derivative (inverseStereoSphere n hn v)).comp (chartTangent n hn v)) v := by
  have hD := ((contMDiff_inverseStereoSphere n hn).mdifferentiableAt (x := v)
    (by simp)).hasMFDerivAt
  have hN := (normal.map.contMDiff.mdifferentiableAt
    (x := inverseStereoSphere n hn v) (by simp)).hasMFDerivAt
  exact (hN.comp v hD).hasFDerivAt

/-- The ordinary derivatives retain both tangency and the original curvature bound. -/
theorem stereographicNormal_derivative_control {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R) (v : normalHyperplane n) :
    (∀ u, ⟪F.stereographicNormal normal n hn v,
      fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ = 0) ∧
    (∀ u, R * ‖fderiv ℝ (F.stereographicNormal normal n hn) v u‖ ≤
      ‖fderiv ℝ (F.stereographicBoundaryParam n hn) v u‖) := by
  rw [(F.boundaryParam_hasFDerivAt n hn v).fderiv,
    (F.normalParam_hasFDerivAt normal n hn v).fderiv]
  constructor
  · intro u
    rw [real_inner_comm]
    exact normal.orthogonal _ _
  · intro u
    exact hc _ _

/-- The actual joint derivative is injective at every strict signed depth. -/
theorem fderiv_stereographicNormalMap_injective {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    Function.Injective (fderiv ℝ (F.stereographicNormalMap normal n hn) p) := by
  have hA := ((F.contDiff_stereographicBoundaryParam n hn).differentiable
    (by simp) p.1).hasFDerivAt
  have hB := ((F.contDiff_stereographicNormal normal n hn).differentiable
    (by simp) p.1).hasFDerivAt
  have hD := hasFDerivAt_normalOffset hA hB (p := p)
  change Function.Injective (fderiv ℝ (fun z : normalHyperplane n × ℝ =>
    F.stereographicBoundaryParam n hn z.1 + z.2 • F.stereographicNormal normal n hn z.1) p)
  rw [hD.fderiv]
  exact joint_normalOffset_injective _ _ _
    (F.fderiv_stereographicBoundaryParam_injective n hn p.1)
    (F.norm_stereographicNormal normal n hn p.1)
    (F.stereographicNormal_derivative_control normal n hn hc p.1).1
    (unit_derivative_orthogonal hB (F.norm_stereographicNormal normal n hn)) hp
    (F.stereographicNormal_derivative_control normal n hn hc p.1).2

/-- The derivative equivalence is constructed from the actual derivative. -/
def stereographicNormalDerivativeEquiv {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    (normalHyperplane n × ℝ) ≃L[ℝ] Ambient d :=
  ((fderiv ℝ (F.stereographicNormalMap normal n hn) p).toLinearMap.linearEquivOfInjective
    (F.fderiv_stereographicNormalMap_injective normal n hn hc p hp)
    (normalFrame n hn).toLinearEquiv.finrank_eq).toContinuousLinearEquiv

theorem hasFDerivAt_stereographicNormalMap {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    HasFDerivAt (F.stereographicNormalMap normal n hn)
      (F.stereographicNormalDerivativeEquiv normal n hn hc p hp).toContinuousLinearMap p := by
  exact ((F.contDiff_stereographicNormalMap normal n hn).differentiable (by simp) p).hasFDerivAt

/-- Actual inverse-function-theorem charts, with smooth inverse at the image point. -/
theorem exists_stereographicNormal_localInverse {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    ∃ e : OpenPartialHomeomorph (normalHyperplane n × ℝ) (Ambient d),
      p ∈ e.source ∧ (e : (normalHyperplane n × ℝ) → Ambient d) =
        F.stereographicNormalMap normal n hn ∧
      ContDiffAt ℝ ∞ e.symm (F.stereographicNormalMap normal n hn p) := by
  have hC := (F.contDiff_stereographicNormalMap normal n hn).contDiffAt (x := p)
  have hD := F.hasFDerivAt_stereographicNormalMap normal n hn hc p hp
  exact ⟨hC.toOpenPartialHomeomorph _ hD (by simp),
    hC.mem_toOpenPartialHomeomorph_source hD (by simp), rfl,
    hC.to_localInverse hD (by simp)⟩

/-- Global tube injectivity gives global injectivity on the stereographic strip. -/
theorem stereographicNormalMap_injOn {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    InjOn (F.stereographicNormalMap normal n hn) (univ ×ˢ Ioo (-R) R) := by
  intro p hp q hq hpq
  have he := hTube (x₁ := (inverseStereoSphere n hn p.1,p.2))
    (x₂ := (inverseStereoSphere n hn q.1,q.2)) ⟨trivial,hp.2⟩ ⟨trivial,hq.2⟩ hpq
  apply Prod.ext
  · apply F.stereographicBoundaryParam_injective n hn
    exact congrArg F.boundaryMap (congrArg Prod.fst he)
  · exact congrArg (fun z : Boundary d × ℝ => z.2) he

/-- Restricting horizontal coordinates to the unit disk gives exactly the
normal coordinates over the intended closed hemisphere, at any chosen depths. -/
theorem image_stereographicNormalMap_closedBall_prod (T : Set ℝ) :
    F.stereographicNormalMap normal n hn ''
      (closedBall (0 : normalHyperplane n) 1 ×ˢ T) =
    WorkingCollar.normalTube F.toImmersedRegion normal ''
      ({x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ} ×ˢ T) := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(inverseStereoSphere n hn p.1,p.2),
      ⟨inverseStereo_inner_nonneg n hn (mem_closedBall_zero_iff.mp hp.1),hp.2⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    refine ⟨(hemisphereStereo n hn x.val,t),
      ⟨mem_closedBall_zero_iff.mpr (norm_hemisphereStereo_le_one n hn
        (mem_sphere_zero_iff_norm.mp x.property) hx),ht⟩,?_⟩
    have he : inverseStereoSphere n hn (hemisphereStereo n hn x.val) = x :=
      Subtype.ext (inverseStereo_hemisphereStereo n hn
        (mem_sphere_zero_iff_norm.mp x.property) hx)
    rw [stereographicNormalMap_eq_normalTube,he]

/-- Every strict-strip point has an actual open inverse chart. -/
theorem stereographicNormalMap_isLocalHomeomorphOn {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    IsLocalHomeomorphOn (F.stereographicNormalMap normal n hn) (univ ×ˢ Ioo (-R) R) := by
  intro p hp
  obtain ⟨e,he,heq,_⟩ := F.exists_stereographicNormal_localInverse normal n hn hc p
    (abs_lt.mpr hp.2)
  exact ⟨e,he,heq.symm⟩

/-- The map on the actual open-strip subtype is open. -/
theorem stereographicNormalMap_isOpenMap_restrict {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    IsOpenMap ((univ ×ˢ Ioo (-R) R).domRestrict
      (F.stereographicNormalMap normal n hn)) := by
  have hs : IsOpen (univ ×ˢ Ioo (-R) R : Set (normalHyperplane n × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hlocal : IsLocalHomeomorph ((univ ×ˢ Ioo (-R) R).domRestrict
      (F.stereographicNormalMap normal n hn)) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact (F.stereographicNormalMap_isLocalHomeomorphOn normal n hn hc).comp
      hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property)
  exact hlocal.isOpenMap

/-- The literal normal-chart image is open in physical space. -/
theorem isOpen_image_stereographicNormalMap {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    IsOpen (F.stereographicNormalMap normal n hn '' (univ ×ˢ Ioo (-R) R)) := by
  simpa only [range_domRestrict] using
    (F.stereographicNormalMap_isOpenMap_restrict normal n hn hc).isOpen_range

/-- One actual open partial homeomorphism over the full strict strip. Its target
is exactly the image of the given normal-coordinate formula. -/
def stereographicNormalChart {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    OpenPartialHomeomorph (normalHyperplane n × ℝ) (Ambient d) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((F.stereographicNormalMap_injOn normal n hn hTube).toPartialEquiv
      (F.stereographicNormalMap normal n hn) (univ ×ˢ Ioo (-R) R))
    (F.contDiff_stereographicNormalMap normal n hn).continuous.continuousOn
    (F.stereographicNormalMap_isOpenMap_restrict normal n hn hc)
    (isOpen_univ.prod isOpen_Ioo)

@[simp] theorem stereographicNormalChart_apply {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (p : normalHyperplane n × ℝ) :
    F.stereographicNormalChart normal n hn hc hTube p =
      F.stereographicNormalMap normal n hn p := rfl

@[simp] theorem stereographicNormalChart_source {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    (F.stereographicNormalChart normal n hn hc hTube).source =
      univ ×ˢ Ioo (-R) R := rfl

@[simp] theorem stereographicNormalChart_target {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    (F.stereographicNormalChart normal n hn hc hTube).target =
      F.stereographicNormalMap normal n hn '' (univ ×ˢ Ioo (-R) R) := rfl

/-- The single canonical inverse is smooth on its entire actual open target. -/
theorem contDiffOn_stereographicNormalChart_symm {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    ContDiffOn ℝ ∞ (F.stereographicNormalChart normal n hn hc hTube).symm
      (F.stereographicNormalMap normal n hn '' (univ ×ˢ Ioo (-R) R)) := by
  intro z hz
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hzt : z ∈ e.target := hz
  have hp := e.map_target hzt
  have ht : |(e.symm z).2| < R := abs_lt.mpr hp.2
  exact (e.contDiffAt_symm hzt
    (F.hasFDerivAt_stereographicNormalMap normal n hn hc (e.symm z) ht)
    (F.contDiff_stereographicNormalMap normal n hn).contDiffAt).contDiffWithinAt

/-- The actual strip and its literal physical image are homeomorphic. -/
def stereographicNormalHomeomorph {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    (univ ×ˢ Ioo (-R) R : Set (normalHyperplane n × ℝ)) ≃ₜ
      (F.stereographicNormalMap normal n hn '' (univ ×ˢ Ioo (-R) R)) :=
  (F.stereographicNormalChart normal n hn hc hTube).toHomeomorphSourceTarget

@[simp] theorem stereographicNormalHomeomorph_apply {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (p : (univ ×ˢ Ioo (-R) R : Set (normalHyperplane n × ℝ))) :
    (F.stereographicNormalHomeomorph normal n hn hc hTube p).val =
      F.stereographicNormalMap normal n hn p.val := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_stereographicNormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_stereographicNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_stereographicNormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap_eq_normalTube,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormal_derivative_control,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_stereographicNormalMap_injective,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalDerivativeEquiv,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasFDerivAt_stereographicNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_stereographicNormal_localInverse,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap_injOn,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_stereographicNormalMap_closedBall_prod,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap_isLocalHomeomorphOn,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap_isOpenMap_restrict,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpen_image_stereographicNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalChart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalChart_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalChart_source,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalChart_target,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_stereographicNormalChart_symm,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
