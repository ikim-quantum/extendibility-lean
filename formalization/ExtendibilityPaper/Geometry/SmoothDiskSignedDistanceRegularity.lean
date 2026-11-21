import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart
import ExtendibilityPaper.Geometry.NormalTubeCoordinates

/-!
# The actual smooth signed height on the full embedded normal tube

The height is the second coordinate of the proved global normal-tube inverse.
The explicit stereographic normal charts prove its smoothness, including at
zero height. Its differential is inner product with the given unit normal at
the nearest boundary source point. No outward-orientation convention is needed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The canonical signed height on the actual tube, totalized by zero outside. -/
def signedNormalHeight (z : Ambient d) : ℝ := by
  classical
  exact if hz : z ∈ thickening R (range F.boundaryMap) then
    (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.2
  else 0

theorem signedNormalHeight_eq_coordinate {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.signedNormalHeight normal hTube z =
      (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.2 := by
  simp only [signedNormalHeight,dite_eq_left hz]

/-- This is precisely the signed coordinate of the actual global homeomorphism. -/
theorem signedNormalHeight_eq_homeomorph (hR : 0 < R)
    (z : thickening R (range F.boundaryMap)) :
    F.signedNormalHeight normal hTube z.val =
      ((F.toImmersedRegion.normalTubeHomeomorph normal hTube hR).symm z).val.2 :=
  F.signedNormalHeight_eq_coordinate normal hTube z.property

@[simp] theorem signedNormalHeight_normalTube (x : Boundary d) (t : ℝ) (ht : |t| < R) :
    F.signedNormalHeight normal hTube (WorkingCollar.normalTube F.toImmersedRegion normal (x,t)) = t := by
  have hz : WorkingCollar.normalTube F.toImmersedRegion normal (x,t) ∈
      thickening R (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨F.boundaryMap x,⟨x,rfl⟩,
      (F.toImmersedRegion.normalTube_dist normal x t).trans_lt ht⟩
  rw [F.signedNormalHeight_eq_coordinate normal hTube hz]
  have he := hTube (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨_,hz⟩).property
    ⟨trivial,abs_lt.mp ht⟩
    (F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨_,hz⟩)
  exact congrArg (fun p : Boundary d × ℝ => p.2) he

/-- The absolute signed height is the actual metric distance to the entire boundary. -/
theorem abs_signedNormalHeight {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    |F.signedNormalHeight normal hTube z| = infDist z (range F.boundaryMap) := by
  let p := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩
  have hpz : WorkingCollar.normalTube F.toImmersedRegion normal p.val = z :=
    F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨z,hz⟩
  rw [← hpz,F.signedNormalHeight_normalTube normal hTube p.val.1 p.val.2
    (abs_lt.mpr p.property.2)]
  exact (F.toImmersedRegion.normalTube_infDist normal hTube p.val.1 p.val.2
    (abs_lt.mpr p.property.2)).symm

omit [NeZero d] in
private theorem inverseStereoSphere_zero (x : Boundary d) :
    inverseStereoSphere x.val (mem_sphere_zero_iff_norm.mp x.property) 0 = x := by
  apply Subtype.ext
  simp [inverseStereoSphere,inverseStereo]

/-- Each physical tube point lies in one of the actual smooth normal charts. -/
theorem exists_signedNormal_chart (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ∃ (n : Ambient d) (hn : ‖n‖ = 1),
      z ∈ (F.stereographicNormalChart normal n hn hc hTube).target := by
  let p := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩
  refine ⟨p.val.1.val,mem_sphere_zero_iff_norm.mp p.val.1.property,
    (0,p.val.2),⟨trivial,p.property.2⟩,?_⟩
  rw [stereographicNormalMap_eq_normalTube,inverseStereoSphere_zero]
  exact F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨z,hz⟩

/-- In each chart the canonical global height is literally the second inverse coordinate. -/
theorem signedNormalHeight_eq_chart (hc : F.toImmersedRegion.CurvatureBound normal R)
    (n : Ambient d) (hn : ‖n‖ = 1) {z : Ambient d}
    (hz : z ∈ (F.stereographicNormalChart normal n hn hc hTube).target) :
    F.signedNormalHeight normal hTube z =
      ((F.stereographicNormalChart normal n hn hc hTube).symm z).2 := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hp := e.map_target hz
  have he : e (e.symm z) = z := e.right_inv hz
  calc
    F.signedNormalHeight normal hTube z = F.signedNormalHeight normal hTube (e (e.symm z)) :=
      congrArg (F.signedNormalHeight normal hTube) he.symm
    _ = (e.symm z).2 :=
      F.signedNormalHeight_normalTube normal hTube
        (inverseStereoSphere n hn (e.symm z).1) _ (abs_lt.mpr hp.2)

/-- Smoothness is proved on the full metric tube, with no hole at its zero section. -/
theorem contDiffAt_signedNormalHeight (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ContDiffAt ℝ ∞ (F.signedNormalHeight normal hTube) z := by
  obtain ⟨n,hn,hzt⟩ := F.exists_signedNormal_chart normal hTube hc hz
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hC : ContDiffAt ℝ ∞ e.symm z :=
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube z hzt).contDiffAt
      (e.open_target.mem_nhds hzt)
  apply hC.snd.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hzt] with y hy
  exact F.signedNormalHeight_eq_chart normal hTube hc n hn hy

theorem contDiffOn_signedNormalHeight (hc : F.toImmersedRegion.CurvatureBound normal R) :
    ContDiffOn ℝ ∞ (F.signedNormalHeight normal hTube)
      (thickening R (range F.boundaryMap)) :=
  fun _ hz => (F.contDiffAt_signedNormalHeight normal hTube hc hz).contDiffWithinAt

/-- The normal coefficient of the chart derivative is exactly the vertical increment. -/
theorem inner_normal_fderiv_stereographicNormalMap
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (n : Ambient d) (hn : ‖n‖ = 1) (p u : normalHyperplane n × ℝ) :
    ⟪F.stereographicNormal normal n hn p.1,
      fderiv ℝ (F.stereographicNormalMap normal n hn) p u⟫_ℝ = u.2 := by
  have hA := ((F.contDiff_stereographicBoundaryParam n hn).differentiable
    (by simp) p.1).hasFDerivAt
  have hB := ((F.contDiff_stereographicNormal normal n hn).differentiable
    (by simp) p.1).hasFDerivAt
  have hD := hasFDerivAt_normalOffset hA hB (p := p)
  change ⟪F.stereographicNormal normal n hn p.1,
    fderiv ℝ (fun z : normalHyperplane n × ℝ =>
      F.stereographicBoundaryParam n hn z.1 + z.2 • F.stereographicNormal normal n hn z.1) p u⟫_ℝ = _
  rw [hD.fderiv]
  simp only [jointNormalDerivative_apply,inner_add_right,inner_smul_right,
    (F.stereographicNormal_derivative_control normal n hn hc p.1).1 u.1,
    unit_derivative_orthogonal hB (F.norm_stereographicNormal normal n hn) u.1,
    real_inner_self_eq_norm_sq,F.norm_stereographicNormal normal n hn p.1]
  ring

/-- The signed height has differential inner product with the given normal,
at every point of every strict normal segment. -/
theorem hasFDerivAt_signedNormalHeight_normalTube
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (x : Boundary d) (t : ℝ) (ht : |t| < R) :
    HasFDerivAt (F.signedNormalHeight normal hTube) (innerSL ℝ (normal.map x))
      (WorkingCollar.normalTube F.toImmersedRegion normal (x,t)) := by
  let n := x.val
  have hn : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  let p : normalHyperplane n × ℝ := (0,t)
  let Φ := F.stereographicNormalMap normal n hn
  have hpx : inverseStereoSphere n hn p.1 = x := inverseStereoSphere_zero x
  have hpz : Φ p = WorkingCollar.normalTube F.toImmersedRegion normal (x,t) := by
    dsimp only [Φ]
    rw [stereographicNormalMap_eq_normalTube,hpx]
  have hz : Φ p ∈ thickening R (range F.boundaryMap) := by
    rw [hpz]
    exact mem_thickening_iff.mpr ⟨F.boundaryMap x,⟨x,rfl⟩,
      (F.toImmersedRegion.normalTube_dist normal x t).trans_lt ht⟩
  have hH := (F.contDiffAt_signedNormalHeight normal hTube hc hz).differentiableAt (by simp)
  have hΦ := (F.contDiff_stereographicNormalMap normal n hn).differentiable (by simp) p
  have heq : (F.signedNormalHeight normal hTube ∘ Φ) =ᶠ[𝓝 p] Prod.snd := by
    have hopen : IsOpen (univ ×ˢ Ioo (-R) R : Set (normalHyperplane n × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds (show p ∈ univ ×ˢ Ioo (-R) R from
      ⟨trivial,abs_lt.mp ht⟩)] with q hq
    exact F.signedNormalHeight_normalTube normal hTube _ _ (abs_lt.mpr hq.2)
  have hcder := (hH.hasFDerivAt.comp p hΦ.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq heq)
  have hDf : fderiv ℝ (F.signedNormalHeight normal hTube) (Φ p) = innerSL ℝ (normal.map x) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := (F.stereographicNormalDerivativeEquiv normal n hn hc p ht).surjective v
    change fderiv ℝ Φ p u = v at hu
    rw [← hu]
    have hh := congrArg (fun D : (normalHyperplane n × ℝ) →L[ℝ] ℝ => D u) hcder
    have hinner := F.inner_normal_fderiv_stereographicNormalMap normal hc n hn p u
    have hnval : F.stereographicNormal normal n hn p.1 = normal.map x := congrArg normal.map hpx
    rw [hnval] at hinner
    exact hh.trans hinner.symm
  rw [← hpz]
  exact hDf ▸ hH.hasFDerivAt

/-- The global signed-height differential uses the actual nearest source foot. -/
theorem hasFDerivAt_signedNormalHeight (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    HasFDerivAt (F.signedNormalHeight normal hTube)
      (innerSL ℝ (normal.map
        (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1)) z := by
  let p := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩
  have h := F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc p.val.1 p.val.2
    (abs_lt.mpr p.property.2)
  rwa [F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨z,hz⟩] at h

/-- The signed-height differential has unit norm throughout the whole tube. -/
theorem norm_fderiv_signedNormalHeight (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ‖fderiv ℝ (F.signedNormalHeight normal hTube) z‖ = 1 := by
  rw [(F.hasFDerivAt_signedNormalHeight normal hTube hc hz).fderiv,innerSL_apply_norm]
  exact normal.norm_one _

/-- Within the tube, height zero is exactly the original physical boundary. -/
theorem signedNormalHeight_eq_zero_iff {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.signedNormalHeight normal hTube z = 0 ↔ z ∈ range F.boundaryMap := by
  constructor
  · intro hh
    let p := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩
    have hp : p.val.2 = 0 := (F.signedNormalHeight_eq_coordinate normal hTube hz).symm.trans hh
    refine ⟨p.val.1,?_⟩
    have he := F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨z,hz⟩
    change F.boundaryMap p.val.1 + p.val.2 • normal.map p.val.1 = z at he
    simpa only [hp,zero_smul,add_zero] using he
  · intro hzB
    apply abs_eq_zero.mp
    rw [F.abs_signedNormalHeight normal hTube hz,infDist_zero_of_mem hzB]

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight_eq_coordinate,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight_eq_homeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight_normalTube,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_signedNormal_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight_eq_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_normal_fderiv_stereographicNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasFDerivAt_signedNormalHeight_normalTube,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasFDerivAt_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.signedNormalHeight_eq_zero_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
