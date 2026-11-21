import ExtendibilityPaper.Geometry.SmoothDiskEquatorOpenChart
import ExtendibilityPaper.Geometry.SmoothDiskOuterBoundary
import ExtendibilityPaper.Geometry.SmoothDiskNormalFootRegularity
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The original parallel wall is a genuine smooth graph in equator coordinates

At a rim point and zero conormal coordinate, the equator chart is literally
the original signed normal ray. The original signed height therefore equals
the vertical parameter exactly, and its vertical differential is the identity.
The implicit-function theorem constructs an actual local smooth graph for
every signed parallel wall strictly inside the original tube. With the derived
outward unit normal and positive height this is the common outer wall.
No graph certificate or additional transversality premise is supplied.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
  (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
  {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))

/-- The original signed-height function pulled back by the actual equator map. -/
def equatorWallHeight (p : normalHyperplane n × ℝ) : ℝ :=
  F.signedNormalHeight normal hTube (F.equatorOpenMap normal n hn R p)

/-- A unit horizontal parameter has zero conormal displacement, so its
vertical line is exactly the original signed normal line. -/
theorem equatorOpenMap_on_rim {v : normalHyperplane n} (hv : ‖v‖ = 1) (t : ℝ) :
    F.equatorOpenMap normal n hn R (v,t) =
      WorkingCollar.normalTube F.toImmersedRegion normal (inverseStereoSphere n hn v,t) := by
  simp only [equatorOpenMap,EquatorRadialCoordinates.decode,hv,inv_one,one_smul,
    sub_self,mul_zero,equatorNormalMap,zero_smul,add_zero]
  rfl

theorem equatorWallHeight_on_rim {v : normalHyperplane n} (hv : ‖v‖ = 1)
    (t : ℝ) (ht : |t| < R) : F.equatorWallHeight normal n hn hTube (v,t) = t := by
  rw [equatorWallHeight,F.equatorOpenMap_on_rim normal n hn hv t]
  exact F.signedNormalHeight_normalTube normal hTube _ _ ht

omit [NeZero d] in
include hR in
theorem equator_rim_height_mem_source {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : |a| < R) :
    (v,a) ∈ EquatorRadialCoordinates.source (normalHyperplane n) R := by
  constructor
  · intro he
    change v = 0 at he
    simp [he] at hv
  · change a^2+(R*(‖v‖-1))^2 < R^2
    rw [hv,sub_self,mul_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero]
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg a) hR.le).mpr ha

include hc hR in
/-- The pulled-back wall is genuinely C∞ near each strict normal ray point. -/
theorem contDiffAt_equatorWallHeight {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : |a| < R) :
    ContDiffAt ℝ ∞ (F.equatorWallHeight normal n hn hTube) (v,a) := by
  have hp := equator_rim_height_mem_source n hR hv ha
  have hΦ := (F.contDiffOn_equatorOpenMap normal n hn hc hR (v,a) hp).contDiffAt
    ((EquatorRadialCoordinates.isOpen_source R).mem_nhds hp)
  have hz : F.equatorOpenMap normal n hn R (v,a) ∈ thickening R (range F.boundaryMap) := by
    rw [F.equatorOpenMap_on_rim normal n hn hv a]
    exact mem_thickening_iff.mpr ⟨F.boundaryMap (inverseStereoSphere n hn v),⟨_,rfl⟩,
      (F.toImmersedRegion.normalTube_dist normal _ a).trans_lt ha⟩
  exact (F.contDiffAt_signedNormalHeight normal hTube hc hz).comp (v,a) hΦ

/-- Vertical differentiation is exactly one, proved from equality to the
original normal-ray height on an actual open interval. -/
theorem hasDerivAt_equatorWallHeight_vertical {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : |a| < R) :
    HasDerivAt (fun t => F.equatorWallHeight normal n hn hTube (v,t)) 1 a := by
  apply (hasDerivAt_id a).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with t ht
  exact F.equatorWallHeight_on_rim normal n hn hTube hv t (abs_lt.mpr ht)

include hc hR in
/-- The actual vertical partial differential is the identity continuous linear map. -/
theorem equatorWallHeight_vertical_fderiv {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : |a| < R) :
    fderiv ℝ (F.equatorWallHeight normal n hn hTube) (v,a) ∘L
      ContinuousLinearMap.inr ℝ (normalHyperplane n) ℝ = ContinuousLinearMap.id ℝ ℝ := by
  have hF := (F.contDiffAt_equatorWallHeight normal n hn hc hR hTube hv ha).differentiableAt (by simp)
  have hcomp := hF.hasFDerivAt.comp a (hasFDerivAt_prodMk_right v a)
  have hvertical := F.hasDerivAt_equatorWallHeight_vertical normal n hn hTube hv ha
  have he := hcomp.unique hvertical.hasFDerivAt
  exact he.trans (by ext; simp)

include hc hR in
/-- The implicit-function theorem constructs the actual local wall graph.
The conclusion is an eventual equivalence in a full open coordinate neighborhood. -/
theorem exists_equator_outerWall_graph {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : |a| < R) :
    ∃ ψ : normalHyperplane n → ℝ, ψ v = a ∧ ContDiffAt ℝ ∞ ψ v ∧
      ∀ᶠ p in 𝓝 (v,a),
        F.signedNormalHeight normal hTube (F.equatorOpenMap normal n hn R p) = a ↔
          ψ p.1 = p.2 := by
  have hF := F.contDiffAt_equatorWallHeight normal n hn hc hR hTube hv ha
  have hd := F.equatorWallHeight_vertical_fderiv normal n hn hc hR hTube hv ha
  have hinv : (fderiv ℝ (F.equatorWallHeight normal n hn hTube) (v,a) ∘L
      ContinuousLinearMap.inr ℝ (normalHyperplane n) ℝ).IsInvertible := by
    rw [hd]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.id ℝ ℝ) (by ext; simp) (by ext; simp)
  let ψ := hF.implicitFunction (by simp) hinv
  refine ⟨ψ,hF.implicitFunction_apply_self (by simp) hinv,
    hF.contDiffAt_implicitFunction (by simp) hinv,?_⟩
  have hbase := F.equatorWallHeight_on_rim normal n hn hTube hv a ha
  filter_upwards [hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p hp
  rw [hbase] at hp
  exact hp

include hc hR in
/-- Conormal displacement is tangent to the original parallel wall at the
outer equator point; its signed-height derivative vanishes exactly. -/
theorem hasDerivAt_equatorWallHeight_conormal (v : normalHyperplane n)
    {a : ℝ} (ha : |a| < R) :
    HasDerivAt (fun s : ℝ => F.signedNormalHeight normal hTube
      (F.stereographicBoundaryParam n hn v + a • F.stereographicNormal normal n hn v +
        s • F.patchConormal normal n hn v)) 0 0 := by
  have hD : HasFDerivAt (F.signedNormalHeight normal hTube)
      (innerSL ℝ (F.stereographicNormal normal n hn v))
      (F.stereographicBoundaryParam n hn v + a • F.stereographicNormal normal n hn v +
        (0 : ℝ) • F.patchConormal normal n hn v) := by
    simpa only [zero_smul,add_zero,stereographicBoundaryParam,stereographicNormal,
      boundaryMap,WorkingCollar.normalTube] using
      F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc
        (inverseStereoSphere n hn v) a ha
  have hcurve := (hasDerivAt_id (0 : ℝ)).smul_const (F.patchConormal normal n hn v)
  have hcomp := hD.comp_hasDerivAt 0
    (hcurve.const_add (F.stereographicBoundaryParam n hn v + a • F.stereographicNormal normal n hn v))
  have horth : ⟪F.stereographicNormal normal n hn v,F.patchConormal normal n hn v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact F.patchConormal_orthogonal normal n hn hc hR v
  simpa only [zero_smul,add_zero,one_smul,innerSL_apply_apply,horth,Function.comp_def,id_eq] using hcomp


/-- In the original tube, the actual outer-buffer frontier is exactly the
positive outward signed-height level. -/
theorem mem_outerFrontier_iff_signedNormalHeight {a : ℝ} (ha : 0 ≤ a) (haR : a < R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    z ∈ frontier (cthickening a F.image) ↔
      F.signedNormalHeight (F.outwardNormal normal hR hTube)
        (F.outwardNormal_normalTube_injOn normal hR hTube) z = a := by
  rw [F.frontier_cthickening_image_eq_outerBoundary normal hR hTube ha haR]
  constructor
  · rintro ⟨x,rfl⟩
    exact F.signedNormalHeight_normalTube (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) x a
      (by simpa only [abs_of_nonneg ha] using haR)
  · intro hheight
    refine ⟨F.normalSourceFoot (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) z,?_⟩
    have he := F.normalSourceFoot_signedHeight_reconstruct (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) hz
    rw [hheight] at he
    exact he

include hc in
/-- The actual physical frontier, with the orientation derived from the raw
disk, is a local C∞ graph in the actual equator coordinates. -/
theorem exists_actual_equator_outerFrontier_graph {v : normalHyperplane n} (hv : ‖v‖ = 1)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    ∃ ψ : normalHyperplane n → ℝ, ψ v = a ∧ ContDiffAt ℝ ∞ ψ v ∧
      ∀ᶠ p in 𝓝 (v,a),
        F.equatorOpenMap (F.outwardNormal normal hR hTube) n hn R p ∈
          frontier (cthickening a F.image) ↔ ψ p.1 = p.2 := by
  let ν := F.outwardNormal normal hR hTube
  have hcν := F.outwardNormal_curvatureBound normal hR hTube hc
  have hi := F.outwardNormal_normalTube_injOn normal hR hTube
  have habs : |a| < R := by rwa [abs_of_nonneg ha]
  obtain ⟨ψ,hψa,hψ,hgraph⟩ := F.exists_equator_outerWall_graph ν n hn hcν hR hi hv habs
  refine ⟨ψ,hψa,hψ,?_⟩
  have hp := equator_rim_height_mem_source n hR hv habs
  have hΦ := (F.contDiffOn_equatorOpenMap ν n hn hcν hR (v,a) hp).contDiffAt
    ((EquatorRadialCoordinates.isOpen_source R).mem_nhds hp)
  have hz : F.equatorOpenMap ν n hn R (v,a) ∈ thickening R (range F.boundaryMap) := by
    rw [F.equatorOpenMap_on_rim ν n hn hv a]
    exact mem_thickening_iff.mpr ⟨F.boundaryMap (inverseStereoSphere n hn v),⟨_,rfl⟩,
      (F.toImmersedRegion.normalTube_dist ν _ a).trans_lt habs⟩
  have hnear := hΦ.continuousAt (isOpen_thickening.mem_nhds hz)
  filter_upwards [hgraph,hnear] with p hgraphp hptube
  exact (F.mem_outerFrontier_iff_signedNormalHeight normal hR hTube ha haR hptube).trans hgraphp

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorWallHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenMap_on_rim,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorWallHeight_on_rim,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equator_rim_height_mem_source,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_equatorWallHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasDerivAt_equatorWallHeight_vertical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorWallHeight_vertical_fderiv,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_equator_outerWall_graph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasDerivAt_equatorWallHeight_conormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_outerFrontier_iff_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_actual_equator_outerFrontier_graph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
