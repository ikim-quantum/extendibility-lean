import ExtendibilityPaper.Geometry.RoundBallTameSphere
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Positive scaling of the actual inward half-line and boundary collar
parameters. Both directions are smooth in the manifold-with-boundary model;
the depth changes by exactly the positive scale. -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

/-- Positive dilation of the one-dimensional inward half-space. -/
def halfSpaceDilation (s : ℝ) (hs : 0<s) :
    Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) ∞ where
  toFun t := ⟨s • t.val,by change 0≤s*t.val 0; exact mul_nonneg hs.le t.property⟩
  invFun t := ⟨s⁻¹ • t.val,by change 0≤s⁻¹*t.val 0; exact mul_nonneg (inv_pos.mpr hs).le t.property⟩
  left_inv t := by apply Subtype.ext; simp [smul_smul,hs.ne']
  right_inv t := by apply Subtype.ext; simp [smul_smul,hs.ne']
  contMDiff_toFun := by
    apply contMDiffOn_univ.mp
    apply RoundBall.contMDiffOn_into_model (𝓡∂ 1)
    change ContMDiffOn (𝓡∂ 1) (𝓡 1) ∞ (fun t : EuclideanHalfSpace 1 => s • t.val) univ
    exact ((contMDiff_const : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (fun _ : EuclideanHalfSpace 1 => s)).smul (𝓡∂ 1).contMDiff).contMDiffOn
  contMDiff_invFun := by
    apply contMDiffOn_univ.mp
    apply RoundBall.contMDiffOn_into_model (𝓡∂ 1)
    change ContMDiffOn (𝓡∂ 1) (𝓡 1) ∞ (fun t : EuclideanHalfSpace 1 => s⁻¹ • t.val) univ
    exact ((contMDiff_const : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (fun _ : EuclideanHalfSpace 1 => s⁻¹)).smul (𝓡∂ 1).contMDiff).contMDiffOn

@[simp] theorem halfSpaceDilation_val (s : ℝ) (hs : 0<s) (t : EuclideanHalfSpace 1) :
    (halfSpaceDilation s hs t).val=s • t.val := rfl

@[simp] theorem halfSpaceDilation_symm_val (s : ℝ) (hs : 0<s) (t : EuclideanHalfSpace 1) :
    ((halfSpaceDilation s hs).symm t).val=s⁻¹ • t.val := rfl

@[simp] theorem halfSpaceDilation_zero (s : ℝ) (hs : 0<s) :
    halfSpaceDilation s hs 0=0 := by
  apply Subtype.ext
  change s • (0 : Ambient 1)=0
  exact smul_zero _

variable {d : ℕ}
variable (N : Type*) [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Keep every boundary source point, and scale only its inward depth. -/
def collarParameterDilation (s : ℝ) (hs : 0<s) :
    Diffeomorph ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (N × EuclideanHalfSpace 1) (N × EuclideanHalfSpace 1) ∞ :=
  (Diffeomorph.refl (𝓡 (d-1)) N ∞).prodCongr (halfSpaceDilation s hs)

@[simp] theorem collarParameterDilation_fst (s : ℝ) (hs : 0<s) (p : N × EuclideanHalfSpace 1) :
    (collarParameterDilation (d:=d) N s hs p).1=p.1 := rfl

@[simp] theorem collarParameterDilation_depth (s : ℝ) (hs : 0<s)
    (p : N × EuclideanHalfSpace 1) :
    ImmersedRegion.collarParameter (collarParameterDilation (d:=d) N s hs p)=
      s*ImmersedRegion.collarParameter p := rfl

@[simp] theorem collarParameterDilation_boundary (s : ℝ) (hs : 0<s) (n : N) :
    collarParameterDilation (d:=d) N s hs (n,0)=(n,0) :=
  Prod.ext rfl (halfSpaceDilation_zero s hs)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.halfSpaceDilation,
      ``ExtendibilityPaper.Geometry.halfSpaceDilation_zero,
      ``ExtendibilityPaper.Geometry.collarParameterDilation,
      ``ExtendibilityPaper.Geometry.collarParameterDilation_depth,
      ``ExtendibilityPaper.Geometry.collarParameterDilation_boundary] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
