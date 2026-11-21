import ExtendibilityPaper.Geometry.ImmersedSimilarity
import ExtendibilityPaper.Geometry.CollarParameterScaling

/-! The genuine inward normal collar of a positively scaled immersion.
Its source is reparametrized by inverse physical scale, so its depth and
curvature radius both increase by exactly that scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace InnerNormalCollar
variable (u : f.InnerNormalCollar normal R) (s : ℝ) (hs : 0<s)

/-- Only the actual collar's inward depth parameter is changed. -/
def similarityChart : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) M :=
  (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs)).toHomeomorph.transOpenPartialHomeomorph u.chart

theorem similarityChart_source :
    (u.similarityChart s hs).source={p | collarParameter p<s*R} := by
  change (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs)) ⁻¹' u.chart.source=_
  rw [u.source_eq]
  ext p
  simp only [mem_preimage,mem_ofPred_eq,collarParameterDilation_depth]
  rw [← div_eq_inv_mul,div_lt_iff₀ hs,mul_comm R s]

theorem similarityChart_target : (u.similarityChart s hs).target=u.chart.target := rfl

variable (c : Ambient d) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- A constructed collar of exact scaled radius, with the same boundary
source points and the same original collar target in the source manifold. -/
def similarity : (f.similarity c s hs L).InnerNormalCollar
    (f.similarityNormal c s hs L normal) (s*R) where
  chart := u.similarityChart s hs
  source_eq := u.similarityChart_source s hs
  smooth := u.smooth.comp
    (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs)).contMDiff.contMDiffOn (fun _ h => h)
  smooth_symm :=
    (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs)).symm.contMDiff.comp_contMDiffOn u.smooth_symm
  boundary_eq n := by
    change u.chart (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs) (n,0))=_
    rw [collarParameterDilation_boundary,u.boundary_eq]
    rfl
  normal_formula p hp := by
    change c+s • L (f.map (u.chart
      (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs) p))) =
      c+s • L (f.boundaryMap p.1)-collarParameter p • L (normal.map p.1)
    have hp' : collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs) p∈u.chart.source := hp
    rw [u.normal_formula (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs) p) hp',
      collarParameterDilation_depth,collarParameterDilation_fst,
      map_sub,map_smul,smul_sub,smul_smul]
    simp only [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    abel

@[simp] theorem similarity_chart_apply (p : N × EuclideanHalfSpace 1) :
    (u.similarity s hs c L).chart p=
      u.chart (collarParameterDilation (d:=d) N s⁻¹ (inv_pos.mpr hs) p) := rfl

@[simp] theorem similarity_chart_target : (u.similarity s hs c L).chart.target=u.chart.target := rfl

end InnerNormalCollar

/-- Positive ambient similarity preserves the exact geometric tameness
conditions at the scaled radius, without an assumed new collar. -/
theorem IsTame.similarity (h : f.IsTame R) (c : Ambient d) (s : ℝ) (hs : 0<s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) : (f.similarity c s hs L).IsTame (s*R) := by
  obtain ⟨hR,normal,hcurv,⟨u⟩⟩ := h
  exact ⟨mul_pos hs hR,f.similarityNormal c s hs L normal,
    f.similarity_curvatureBound c s hs L hcurv,⟨u.similarity s hs c L⟩⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarityChart_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarityChart_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity_chart_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.IsTame.similarity] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
