import ExtendibilityPaper.SectionNine.MergingSmoothRimDistanceLevel
import ExtendibilityPaper.SectionNine.MergingCapLatitude
import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# The squared distance to a physical latitude rim is smooth

The rim of either merging cap is the image of a latitude of the unit sphere
under the boundary of a smooth disk. In the stereographic normal chart about
the cap axis it is the common zero set of the signed height and of the
squared stereographic radius minus `1/3`. Both are `C∞` on the open chart
target with jointly surjective differentials along the rim, so the general
theorem for codimension-two regular levels applies: with reach `s`, the
nearest-point map and the squared distance are `C∞` on the whole open tube of
radius `s`. In dimension two the rim is a pair of points and in dimension one
it is empty; neither case is special.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry RoundBall Set Metric Function
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) (u : Bool)

omit [NeZero d] in
theorem rim_by_axis : rim i u = {x : Boundary d | ⟪capAxis i u,x.val⟫_ℝ = 1/2} := by
  ext n
  cases u <;> simp [rim,capAxis,EuclideanSpace.inner_single_left]
  constructor <;> intro h <;> linarith

/-- The physical rim is compact. -/
theorem isCompact_rimImage : IsCompact (F.boundaryMap '' rim i u) :=
  (isClosed_eq (continuous_boundary_coordinate i) continuous_const).isCompact.image
    F.boundaryMap.contMDiff.continuous

omit [NeZero d] in
/-- A stereographic parameter lies on the rim exactly at radius `1/√3`. -/
theorem inverseStereoSphere_mem_rim (v : normalHyperplane (capAxis i u)) :
    inverseStereoSphere (capAxis i u) (capAxis_norm i u) v ∈ rim i u ↔
      ‖v‖^2 = capRadius^2 := by
  rw [rim_by_axis,capRadius_sq]
  change ⟪capAxis i u,inverseStereo (capAxis i u) v⟫_ℝ = 1/2 ↔ _
  rw [inverseStereo_inner _ (capAxis_norm i u),div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (curv : F.toImmersedRegion.CurvatureBound ν s)

/-- The stereographic normal chart about the cap axis. -/
def rimChart : OpenPartialHomeomorph (normalHyperplane (capAxis i u) × ℝ) (Ambient d) :=
  F.stereographicNormalChart ν (capAxis i u) (capAxis_norm i u) curv tube

/-- The first defining function of the rim: the signed height. -/
def rimHeight (z : Ambient d) : ℝ := ((rimChart F i u ν tube curv).symm z).2

/-- The second defining function: squared stereographic radius minus `1/3`. -/
def rimLatitude (z : Ambient d) : ℝ :=
  ‖((rimChart F i u ν tube curv).symm z).1‖^2 - capRadius^2

theorem contDiffOn_rimHeight :
    ContDiffOn ℝ ∞ (rimHeight F i u ν tube curv) (rimChart F i u ν tube curv).target :=
  (F.contDiffOn_stereographicNormalChart_symm ν (capAxis i u) (capAxis_norm i u) curv tube).snd

theorem contDiffOn_rimLatitude :
    ContDiffOn ℝ ∞ (rimLatitude F i u ν tube curv) (rimChart F i u ν tube curv).target :=
  ((F.contDiffOn_stereographicNormalChart_symm ν (capAxis i u) (capAxis_norm i u) curv
    tube).fst.norm_sq ℝ).sub contDiffOn_const

/-- A point of the rim is the chart image of a parameter of radius `1/√3` at
height zero. -/
theorem rimImage_chart (hs : 0 < s) {z : Ambient d} (hz : z ∈ F.boundaryMap '' rim i u) :
    z ∈ (rimChart F i u ν tube curv).target ∧ rimHeight F i u ν tube curv z = 0 ∧
      rimLatitude F i u ν tube curv z = 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  let n := capAxis i u
  have hn : ‖n‖ = 1 := capAxis_norm i u
  have hxn : ⟪n,x.val⟫_ℝ = 1/2 := by
    have h := hx
    rw [rim_by_axis] at h
    exact h
  let v := hemisphereStereo n hn x.val
  have hv : inverseStereoSphere n hn v = x :=
    Subtype.ext (inverseStereo_hemisphereStereo n hn (mem_sphere_zero_iff_norm.mp x.property)
      (by linarith))
  let e := rimChart F i u ν tube curv
  have hsource : (v,(0:ℝ)) ∈ e.source := ⟨trivial,by constructor <;> linarith⟩
  have himage : e (v,0) = F.boundaryMap x := by
    change F.stereographicBoundaryParam n hn v + (0:ℝ) • _ = _
    rw [zero_smul,add_zero]
    exact congrArg F.boundaryMap hv
  have hsymm : e.symm (F.boundaryMap x) = (v,0) := by
    rw [← himage]
    exact e.left_inv hsource
  refine ⟨himage ▸ e.map_source hsource,?_,?_⟩
  · change (e.symm (F.boundaryMap x)).2 = 0
    rw [hsymm]
  · change ‖(e.symm (F.boundaryMap x)).1‖^2 - capRadius^2 = 0
    rw [hsymm,sub_eq_zero]
    exact (inverseStereoSphere_mem_rim i u v).mp (hv ▸ hx)

/-- Inside the chart target the two functions cut out exactly the rim. -/
theorem mem_rimImage_of_zero {z : Ambient d} (hz : z ∈ (rimChart F i u ν tube curv).target)
    (h₁ : rimHeight F i u ν tube curv z = 0) (h₂ : rimLatitude F i u ν tube curv z = 0) :
    z ∈ F.boundaryMap '' rim i u := by
  let e := rimChart F i u ν tube curv
  have hright : e (e.symm z) = z := e.right_inv hz
  change (e.symm z).2 = 0 at h₁
  change ‖(e.symm z).1‖^2 - capRadius^2 = 0 at h₂
  refine ⟨inverseStereoSphere (capAxis i u) (capAxis_norm i u) (e.symm z).1,
    (inverseStereoSphere_mem_rim i u _).mpr (sub_eq_zero.mp h₂),?_⟩
  have hvalue : e (e.symm z) = F.boundaryMap
      (inverseStereoSphere (capAxis i u) (capAxis_norm i u) (e.symm z).1) := by
    change F.stereographicBoundaryParam (capAxis i u) (capAxis_norm i u) (e.symm z).1 +
      (e.symm z).2 • _ = _
    rw [h₁,zero_smul,add_zero]
    rfl
  exact hvalue.symm.trans hright

/-- The differentials of the two defining functions are jointly surjective at
every point of the rim. -/
theorem rim_defining_surjective (hs : 0 < s) {z : Ambient d}
    (hz : z ∈ F.boundaryMap '' rim i u) :
    Surjective fun w : Ambient d =>
      (fderiv ℝ (rimHeight F i u ν tube curv) z w,fderiv ℝ (rimLatitude F i u ν tube curv) z w) := by
  obtain ⟨hzt,h₁,h₂⟩ := rimImage_chart F i u ν tube curv hs hz
  let e := rimChart F i u ν tube curv
  have hp := e.map_target hzt
  have ht : |(e.symm z).2| < s := abs_lt.mpr hp.2
  let A := F.stereographicNormalDerivativeEquiv ν (capAxis i u) (capAxis_norm i u) curv
    (e.symm z) ht
  have hinv : HasFDerivAt e.symm (A.symm : Ambient d →L[ℝ] normalHyperplane (capAxis i u) × ℝ) z :=
    e.hasFDerivAt_symm hzt
      (F.hasFDerivAt_stereographicNormalMap ν (capAxis i u) (capAxis_norm i u) curv (e.symm z) ht)
  have hheight : HasFDerivAt (rimHeight F i u ν tube curv) _ z := hinv.snd
  have hlat : HasFDerivAt (rimLatitude F i u ν tube curv) _ z := (hinv.fst.norm_sq).sub_const _
  have hrad : ‖(e.symm z).1‖^2 = 1/3 := by
    change ‖(e.symm z).1‖^2 - capRadius^2 = 0 at h₂
    rw [capRadius_sq] at h₂
    linarith
  intro c
  refine ⟨A ((3*c.2/2) • (e.symm z).1,c.1),?_⟩
  rw [hheight.fderiv,hlat.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,smul_apply,ContinuousLinearMap.coe_fst',
      innerSL_apply_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,hrad,nsmul_eq_mul,
      Nat.cast_ofNat]
    ring

include ν tube curv in
/-- With reach `s`, the nearest-point map of the physical rim is `C∞` on the
open tube of radius `s`. -/
theorem contDiffOn_rim_nearest (hs : 0 < s) (hΓ : HasReach (F.boundaryMap '' rim i u) s) :
    ContDiffOn ℝ ∞ (NearestPoint.extension (isCompact_rimImage F i u) s)
      (thickening s (F.boundaryMap '' rim i u)) :=
  RegularPair.contDiffOn_extension (isCompact_rimImage F i u) hs hΓ
    (rimChart F i u ν tube curv).open_target (contDiffOn_rimHeight F i u ν tube curv)
    (contDiffOn_rimLatitude F i u ν tube curv)
    (fun _ hz => (rimImage_chart F i u ν tube curv hs hz).1)
    (fun _ hz => (rimImage_chart F i u ν tube curv hs hz).2)
    (fun _ hz h₁ h₂ => mem_rimImage_of_zero F i u ν tube curv hz h₁ h₂)
    (fun _ hz => rim_defining_surjective F i u ν tube curv hs hz)

include ν tube curv in
/-- With reach `s`, the squared distance to the physical rim is `C∞` on the
open tube of radius `s`, including on the rim itself. -/
theorem contDiffOn_rim_infDist_sq (hs : 0 < s) (hΓ : HasReach (F.boundaryMap '' rim i u) s) :
    ContDiffOn ℝ ∞ (fun z : Ambient d => infDist z (F.boundaryMap '' rim i u) ^ 2)
      (thickening s (F.boundaryMap '' rim i u)) :=
  RegularPair.contDiffOn_infDist_sq (isCompact_rimImage F i u) hs hΓ
    (rimChart F i u ν tube curv).open_target (contDiffOn_rimHeight F i u ν tube curv)
    (contDiffOn_rimLatitude F i u ν tube curv)
    (fun _ hz => (rimImage_chart F i u ν tube curv hs hz).1)
    (fun _ hz => (rimImage_chart F i u ν tube curv hs hz).2)
    (fun _ hz h₁ h₂ => mem_rimImage_of_zero F i u ν tube curv hz h₁ h₂)
    (fun _ hz => rim_defining_surjective F i u ν tube curv hs hz)

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.rimImage_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mem_rimImage_of_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.rim_defining_surjective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_rim_nearest,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_rim_infDist_sq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
