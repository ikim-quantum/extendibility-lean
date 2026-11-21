import ExtendibilityPaper.Geometry.SmoothHoledBallBoundary

/-!
# Local transfer of the actual holed-ball curvature estimate

The source may be any charted space. A local physical parametrization of
the literal product zero level inherits the inner or outer normal formula.
Thus the normal's smoothness and its tangent curvature bound follow from
those formulas, without a separately supplied smooth normal or host atlas.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} {g : Ambient d → ℝ} {w L : ℝ} {c : Ambient d}
variable (hg : ContDiff ℝ ∞ g) (hL : 0<L)
  (hhole : {z | g z≤w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z=w}, 0<‖fderiv ℝ g z.val‖)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ E B}
  {P : Type*} [TopologicalSpace P] [ChartedSpace B P]
  {H N : P → Ambient d} {x : P}
  (hH : ContMDiffAt J (𝓡 d) ∞ H x)
  (hzero : ∀ᶠ y in 𝓝 x, definingFunction g w c L (H y)=0)
  (hN : N =ᶠ[𝓝 x] (fun y => SmoothLevel.normal (definingFunction g w c L) (H y)))

include hg hL hhole hreg hH hzero hN in
/-- The local normal is smooth as a consequence of the actual product-level
formula and the regularity of the inner defining level. -/
theorem local_normal_contMDiffAt : ContMDiffAt J (𝓡 d) ∞ N x := by
  have hpos : 0<‖fderiv ℝ (definingFunction g w c L) (H x)‖ :=
    norm_fderiv_pos_zero hg hL hhole hreg ⟨H x,hzero.self_of_nhds⟩
  have hh : ContDiffAt ℝ ∞ (SmoothLevel.normal (definingFunction g w c L)) (H x) :=
    SmoothLevel.contDiffAt_normal (contDiff_definingFunction hg w c L) hpos
  exact (hh.comp_contMDiffAt (f := H) (x := x) hH).congr_of_eventuallyEq hN


include hL hhole hH hzero in
/-- The inner component is forced locally by the strict outer-ball separation. -/
theorem local_eventually_inner (hx : g (H x)=w) :
    ∀ᶠ y in 𝓝 x, g (H y)=w := by
  have hb : dist (H x) c<L := hhole hx.le
  have hc : ContinuousAt (fun y => dist (H y) c) x := hH.continuousAt.dist continuousAt_const
  filter_upwards [hzero,hc.eventually (gt_mem_nhds hb)] with y hy hby
  have hz : H y ∈ {z | g z=w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact hy
  rcases hz with hz | hz
  · exact hz
  · exact (ne_of_lt hby hz).elim

include hg hL hhole hH hzero in
/-- The outer component is forced locally because the hole value is strictly
above its level on the outer sphere. -/
theorem local_eventually_outer (hx : H x∈sphere c L) :
    ∀ᶠ y in 𝓝 x, H y∈sphere c L := by
  have hb : w<g (H x) := by
    by_contra hn
    have hh : dist (H x) c<L := hhole (le_of_not_gt hn)
    exact (ne_of_lt hh) hx
  have hc : ContinuousAt (fun y => g (H y)) x := hg.continuous.continuousAt.comp hH.continuousAt
  filter_upwards [hzero,hc.eventually (lt_mem_nhds hb)] with y hy hby
  have hz : H y ∈ {z | g z=w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact hy
  rcases hz with hz | hz
  · exact (ne_of_gt hby hz).elim
  · exact hz

include hg hL hhole hreg hH hzero hN in
/-- Exact derivative transfer on a locally parametrized inner component. -/
theorem local_normal_mfderiv_inner (hx : g (H x)=w) :
    mfderiv J (𝓡 d) N x =
      (-(fderiv ℝ (SmoothLevel.normal g) (H x))).comp (mfderiv J (𝓡 d) H x) := by
  have hi := (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  have hn := ((SmoothLevel.contDiffAt_normal hg (hreg ⟨H x,hx⟩)).differentiableAt
    (by simp)).hasFDerivAt.neg
  have hc := hn.hasMFDerivAt.comp x hi
  have he : N =ᶠ[𝓝 x] (fun y => -SmoothLevel.normal g (H y)) := by
    filter_upwards [hN,local_eventually_inner hL hhole hH hzero hx] with y hy hz
    exact hy.trans (normal_inner hg hL hhole hz)
  exact (hc.congr_of_eventuallyEq_abuse he).mfderiv

include hg hL hhole hH hzero hN in
/-- Exact derivative transfer on a locally parametrized outer component. -/
theorem local_normal_mfderiv_outer (hx : H x∈sphere c L) :
    mfderiv J (𝓡 d) N x = L⁻¹ • mfderiv J (𝓡 d) H x := by
  have hi := (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  have hn := ((hasFDerivAt_id (𝕜 := ℝ) (H x)).sub_const c).const_smul L⁻¹
  have hc := hn.hasMFDerivAt.comp x hi
  have he : N =ᶠ[𝓝 x] (fun y => L⁻¹ • (H y-c)) := by
    filter_upwards [hN,local_eventually_outer hg hL hhole hH hzero hx] with y hy hz
    exact hy.trans (normal_outer hg hL hhole hz)
  trans ((L⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)).comp (mfderiv J (𝓡 d) H x))
  · exact (hc.congr_of_eventuallyEq_abuse he).mfderiv
  · ext v
    rfl

include hg hL hhole hreg hH hzero hN in
/-- An actual local product-level physical formula transfers the proved hole
normal bound and the outer radius bound to every source tangent vector. -/
theorem local_normal_curvature_le {r : ℝ} (hr : 0≤r) (hrL : r≤L)
    (hbound : ∀ z : Ambient d, g z=w → r*‖fderiv ℝ (SmoothLevel.normal g) z‖≤1)
    (v : TangentSpace J x) :
    r*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) N x v) ≤ @norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v) := by
  have hx : H x ∈ {z | g z=w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact hzero.self_of_nhds
  rcases hx with hx | hx
  · rw [local_normal_mfderiv_inner hg hL hhole hreg hH hzero hN hx]
    change r*‖-(fderiv ℝ (SmoothLevel.normal g) (H x) (mfderiv J (𝓡 d) H x v))‖ ≤
      @norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v)
    rw [norm_neg]
    calc
      r*‖fderiv ℝ (SmoothLevel.normal g) (H x) (mfderiv J (𝓡 d) H x v)‖ ≤
          r*(‖fderiv ℝ (SmoothLevel.normal g) (H x)‖*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v)) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) (H x)).le_opNorm _) hr
      _ = (r*‖fderiv ℝ (SmoothLevel.normal g) (H x)‖)*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v) := by ring
      _ ≤ 1*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v) := mul_le_mul_of_nonneg_right (hbound (H x) hx) (norm_nonneg _)
      _ = _ := one_mul _
  · rw [local_normal_mfderiv_outer hg hL hhole hH hzero hN hx,
      smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    have hfactor : r*L⁻¹≤1 := (mul_inv_le_iff₀ hL).mpr (by simpa using hrL)
    calc
      r*(L⁻¹*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v)) = (r*L⁻¹)*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v) := by ring
      _ ≤ 1*@norm (Ambient d) inferInstance (mfderiv J (𝓡 d) H x v) := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ = _ := one_mul _

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_normal_contMDiffAt,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_eventually_inner,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_eventually_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_normal_mfderiv_inner,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_normal_mfderiv_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.local_normal_curvature_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
