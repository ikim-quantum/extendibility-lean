import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterBoundary
import ExtendibilityPaper.Geometry.RoundBallCharts

/-! An explicit outer boundary occurrence of the actual compatible host.
It supplies defaults for total collar charts without replacing the source. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

/-- The explicit shared occurrence in the positive first-coordinate direction
on the outer sphere. -/
def regularCompatibleHostBoundaryBasepoint :
    F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb :=
  F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb
    ⟨F.outerBallCenter+(L+b) • RoundBall.e0 d,by
      simp only [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,
        RoundBall.norm_e0,mul_one,Real.norm_of_nonneg (by linarith : 0≤L+b)]⟩

@[simp] theorem regularCompatibleHostBoundaryBasepoint_physical :
    F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.regularCompatibleHostBoundaryBasepoint i htame hΓ ha haR hL hcover hmargin hb).val =
        F.outerBallCenter+(L+b) • RoundBall.e0 d := rfl

@[simp] theorem regularCompatibleHostBoundaryBasepoint_height :
    (F.regularCompatibleHostBoundaryBasepoint i htame hΓ ha haR hL hcover hmargin hb).val.val.2=0 :=
  F.regularCompatibleHostOuterBoundary_height i htame hΓ ha haR hL hcover hmargin hb _

theorem nonempty_regularCompatibleHostBoundary :
    Nonempty (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  ⟨F.regularCompatibleHostBoundaryBasepoint i htame hΓ ha haR hL hcover hmargin hb⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundaryBasepoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundaryBasepoint_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundaryBasepoint_height,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nonempty_regularCompatibleHostBoundary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
