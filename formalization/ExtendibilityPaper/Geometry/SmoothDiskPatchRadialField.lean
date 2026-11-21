import ExtendibilityPaper.Geometry.SmoothDiskPatchConormal

/-! # The actual radial vector field of the stereographic normal chart

Pulling coordinate dilation forward gives a smooth physical vector field.
Its exact tangential, conormal and normal-derivative identities are the
geometric inputs for an outward estimate on small patch neighborhoods.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The physical image of the literal coordinate radial vector. -/
def patchRadialField (z : Ambient d) : Ambient d :=
  let p := (F.stereographicNormalChart normal n hn hc hTube).symm z
  fderiv ℝ (F.stereographicNormalMap normal n hn) p p

theorem contDiffOn_patchRadialField :
    ContDiffOn ℝ ∞ (F.patchRadialField normal n hn hc hTube)
      (F.stereographicNormalChart normal n hn hc hTube).target := by
  have hi := F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube
  have hD : ContDiff ℝ ∞ (fderiv ℝ (F.stereographicNormalMap normal n hn)) :=
    (F.contDiff_stereographicNormalMap normal n hn).fderiv_right (by simp)
  exact (hD.comp_contDiffOn hi).clm_apply hi

/-- The vector field agrees with coordinate radial differentiation throughout
the entire strict normal strip. -/
theorem patchRadialField_apply_chart (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    F.patchRadialField normal n hn hc hTube (F.stereographicNormalMap normal n hn p)=
      fderiv ℝ (F.stereographicNormalMap normal n hn) p p := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : p∈e.source := ⟨trivial,abs_lt.mp hp⟩
  change fderiv ℝ (F.stereographicNormalMap normal n hn) (e.symm (e p)) (e.symm (e p))=_
  rw [e.left_inv hs]

/-- The signed normal component of the radial field is exactly the height. -/
theorem inner_normal_patchRadialField_chart (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    ⟪F.stereographicNormal normal n hn p.1,
      F.patchRadialField normal n hn hc hTube (F.stereographicNormalMap normal n hn p)⟫_ℝ=p.2 := by
  rw [F.patchRadialField_apply_chart normal n hn hc hTube p hp]
  exact F.inner_normal_fderiv_stereographicNormalMap normal hc n hn p p

include hR in
/-- At the patch itself this is the physical source-radial tangent. -/
theorem patchRadialField_boundaryParam (v : normalHyperplane n) :
    F.patchRadialField normal n hn hc hTube (F.stereographicBoundaryParam n hn v)=
      fderiv ℝ (F.stereographicBoundaryParam n hn) v v := by
  have hh := F.patchRadialField_apply_chart normal n hn hc hTube (v,0) (by simpa using hR)
  simp only [stereographicNormalMap,zero_smul,add_zero] at hh
  rw [hh]
  rw [(F.hasFDerivAt_stereographicNormalMap normal n hn hc (v,0)
    (by simpa using hR)).fderiv]
  change F.stereographicNormalDerivativeEquiv normal n hn hc (v,0)
    (by simpa using hR) (v,0) = _
  simpa only [Prod.fst,Prod.snd,zero_smul,add_zero] using
    F.stereographicNormalDerivativeEquiv_zero_apply normal n hn hc hR v (v,0)

include hR in
theorem inner_normal_patchRadialField_boundary (v : normalHyperplane n) :
    ⟪F.stereographicNormal normal n hn v,
      F.patchRadialField normal n hn hc hTube (F.stereographicBoundaryParam n hn v)⟫_ℝ=0 := by
  simpa only [stereographicNormalMap,zero_smul,add_zero] using
    F.inner_normal_patchRadialField_chart normal n hn hc hTube (v,0) (by simpa using hR)

include hR in
/-- The physical conormal has the exact positive source-radial pairing. -/
theorem inner_conormal_patchRadialField_boundary (v : normalHyperplane n) :
    ⟪F.patchConormal normal n hn v,
      F.patchRadialField normal n hn hc hTube (F.stereographicBoundaryParam n hn v)⟫_ℝ=
      ‖F.patchConormalRaw normal n hn v‖⁻¹*‖v‖^2 := by
  rw [F.patchRadialField_boundaryParam normal n hn hc hR hTube,
    F.patchConormal_pairing normal n hn hc hR,real_inner_self_eq_norm_sq]

include hR in
theorem inner_conormal_patchRadialField_pos {v : normalHyperplane n} (hv : v≠0) :
    0<⟪F.patchConormal normal n hn v,
      F.patchRadialField normal n hn hc hTube (F.stereographicBoundaryParam n hn v)⟫_ℝ := by
  rw [F.patchRadialField_boundaryParam normal n hn hc hR hTube]
  exact F.patchConormal_outward normal n hn hc hR hv

include hR in
/-- The coefficient of the first normal variation is EXACTLY one. This
identity controls the face of a thin patch neighborhood, where the zeroth
order outward conormal term vanishes. -/
theorem inner_normal_fderiv_patchRadialField_normal (v : normalHyperplane n) :
    ⟪F.stereographicNormal normal n hn v,
      fderiv ℝ (F.patchRadialField normal n hn hc hTube)
        (F.stereographicBoundaryParam n hn v) (F.stereographicNormal normal n hn v)⟫_ℝ=1 := by
  let q := F.stereographicBoundaryParam n hn v
  let N := F.stereographicNormal normal n hn v
  let W := F.patchRadialField normal n hn hc hTube
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : (v,0)∈e.source := ⟨trivial,by simpa using neg_neg_of_pos hR,hR⟩
  have he : e (v,0)=q := by
    change F.stereographicNormalMap normal n hn (v,0)=q
    simp only [stereographicNormalMap,zero_smul,add_zero,q]
  have hq : q∈e.target := he ▸ e.map_source hs
  have hW : ContDiffAt ℝ ∞ W q :=
    (F.contDiffOn_patchRadialField normal n hn hc hTube).contDiffAt (e.open_target.mem_nhds hq)
  have hline : HasDerivAt (fun t : ℝ => q+t • N) N 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const N).const_add q
  have hWD : HasDerivAt (fun t : ℝ => W (q+t • N)) (fderiv ℝ W q N) 0 := by
    have hdW : HasFDerivAt W (fderiv ℝ W q) (q + (0:ℝ) • N) := by
      simpa only [zero_smul,add_zero] using (hW.differentiableAt (by simp)).hasFDerivAt
    simpa only [zero_smul,add_zero,Function.comp_def] using
      hdW.comp_hasDerivAt 0 hline
  have hd := (innerSL ℝ N).hasFDerivAt.comp_hasDerivAt 0 hWD
  have hevent : (fun t : ℝ => ⟪N,W (q+t • N)⟫_ℝ)=ᶠ[𝓝 0] (fun t => t) := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hR) hR] with t ht
    exact F.inner_normal_patchRadialField_chart normal n hn hc hTube (v,t) (abs_lt.mpr ht)
  have hid : HasDerivAt (fun t : ℝ => ⟪N,W (q+t • N)⟫_ℝ) 1 0 :=
    (hasDerivAt_id (0:ℝ)).congr_of_eventuallyEq hevent
  exact hd.unique hid

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadialField,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_patchRadialField,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadialField_apply_chart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_normal_patchRadialField_chart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadialField_boundaryParam,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_normal_patchRadialField_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_conormal_patchRadialField_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_conormal_patchRadialField_pos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_normal_fderiv_patchRadialField_normal] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
