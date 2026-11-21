import ExtendibilityPaper.Geometry.ImmersedLocalDilation
import ExtendibilityPaper.Geometry.CollarParameterPiecewiseScaling

/-! A genuine inward collar after boundary-componentwise ambient dilation.
The input is the actual affine formula on straight physical collar segments.
The new smooth chart is the old chart with inverse-scaled depth, restricted
to the requested radius. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable (u : f.InnerNormalCollar normal R) (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0<s)

/-- The unreduced inverse-depth chart; its domain may have different depths
on the selected and complementary boundary components. -/
def localDilationChart : OpenPartialHomeomorph (N×EuclideanHalfSpace 1) M :=
  (collarParameterPiecewiseDilation (d:=d) K hK s hs).symm.toHomeomorph.transOpenPartialHomeomorph u.chart

theorem localDilationChart_source :
    (u.localDilationChart K hK s hs).source=
      {p | if p.1∈K then collarParameter p<s*R else collarParameter p<R} := by
  change (collarParameterPiecewiseDilation (d:=d) K hK s hs).symm ⁻¹' u.chart.source=_
  rw [u.source_eq,collarParameterPiecewiseDilation_symm_preimage_depth_lt]

theorem localDilationChart_source_of_depth {Q : ℝ}
    (hQ : ∀n, Q≤(if n∈K then s else 1)*R)
    {p : N×EuclideanHalfSpace 1} (hp : collarParameter p<Q) :
    p∈(u.localDilationChart K hK s hs).source := by
  rw [u.localDilationChart_source]
  change (if p.1∈K then collarParameter p<s*R else collarParameter p<R)
  have hh := hp.trans_le (hQ p.1)
  split_ifs at hh ⊢ <;> simpa using hh

variable (H : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (c : N → Ambient d)
    (hlocal : ∀n, (H : Ambient d→Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+(if n∈K then s else 1) • z))

/-- Actual collar construction, allowing every requested radius below the
componentwise scaled source radius. No collar of the transformed immersion
is an input. -/
def localDilation {Q : ℝ} (hQ : ∀n, Q≤(if n∈K then s else 1)*R)
    (hsegment : ∀n t, 0≤t → t<R →
      H (f.boundaryMap n-t • normal.map n)=
        H (f.boundaryMap n)-((if n∈K then s else 1)*t) • normal.map n) :
    (f.postcompose H).InnerNormalCollar
      (f.postcomposeNormal H normal c (fun n => if n∈K then s else 1) hlocal) Q where
  chart := (u.localDilationChart K hK s hs).restrOpen {p | collarParameter p<Q}
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun _ hp => u.localDilationChart_source_of_depth K hK s hs hQ hp)
  smooth := (u.smooth.comp
    (collarParameterPiecewiseDilation (d:=d) K hK s hs).symm.contMDiff.contMDiffOn
      (fun _ h => h)).mono inter_subset_left
  smooth_symm := ((collarParameterPiecewiseDilation (d:=d) K hK s hs).contMDiff.comp_contMDiffOn
    u.smooth_symm).mono inter_subset_left
  boundary_eq n := by
    change u.chart ((collarParameterPiecewiseDilation (d:=d) K hK s hs).symm (n,0))=_
    rw [collarParameterPiecewiseDilation_symm_boundary,u.boundary_eq]
    rfl
  normal_formula p hp := by
    let e := collarParameterPiecewiseDilation (d:=d) K hK s hs
    have hp' : e.symm p∈u.chart.source := hp.1
    have ht : collarParameter (e.symm p)<R := by
      rwa [u.source_eq] at hp'
    change H (f.map (u.chart (e.symm p)))=
      H (f.boundaryMap p.1)-collarParameter p • normal.map p.1
    rw [u.normal_formula (e.symm p) hp']
    rw [hsegment _ _ (collarParameter_nonneg _) ht]
    dsimp only [e]
    rw [collarParameterPiecewiseDilation_symm_fst,collarParameterPiecewiseDilation_symm_depth]
    split_ifs
    · rw [mul_div_cancel₀ _ hs.ne']
    · rw [one_mul]

@[simp] theorem localDilation_chart_apply {Q : ℝ}
    (hQ : ∀n, Q≤(if n∈K then s else 1)*R)
    (hsegment : ∀n t, 0≤t → t<R →
      H (f.boundaryMap n-t • normal.map n)=
        H (f.boundaryMap n)-((if n∈K then s else 1)*t) • normal.map n)
    (p : N×EuclideanHalfSpace 1) :
    (u.localDilation K hK s hs H c hlocal hQ hsegment).chart p=
      u.chart ((collarParameterPiecewiseDilation (d:=d) K hK s hs).symm p) := rfl

/-- In particular, expansion on selected components preserves the old collar
radius and keeps the complementary depth parametrization unchanged. -/
def localExpansion (hs1 : 1≤s) (hR : 0≤R)
    (hsegment : ∀n t, 0≤t → t<R →
      H (f.boundaryMap n-t • normal.map n)=
        H (f.boundaryMap n)-((if n∈K then s else 1)*t) • normal.map n) :
    (f.postcompose H).InnerNormalCollar
      (f.postcomposeNormal H normal c (fun n => if n∈K then s else 1) hlocal) R :=
  u.localDilation K hK s hs H c hlocal
    (fun n => by split_ifs <;> nlinarith) hsegment

include u hK hs c hlocal in
/-- The constructed collar and the local affine curvature formula give
actual tameness at every positive admissible radius. -/
theorem localDilation_isTame {Q : ℝ} (hQpos : 0<Q)
    (hQ : ∀n, Q≤(if n∈K then s else 1)*R)
    (hcurv : f.CurvatureBound normal R)
    (hsegment : ∀n t, 0≤t → t<R →
      H (f.boundaryMap n-t • normal.map n)=
        H (f.boundaryMap n)-((if n∈K then s else 1)*t) • normal.map n) :
    (f.postcompose H).IsTame Q := by
  refine ⟨hQpos,f.postcomposeNormal H normal c (fun n => if n∈K then s else 1) hlocal,?_,
    ⟨u.localDilation K hK s hs H c hlocal hQ hsegment⟩⟩
  exact f.postcompose_curvatureBound H normal c (fun n => if n∈K then s else 1) hlocal
    (fun n => by split_ifs; exact hs.le; norm_num) hcurv hQ

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilationChart_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilationChart_source_of_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localExpansion,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation_isTame] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
