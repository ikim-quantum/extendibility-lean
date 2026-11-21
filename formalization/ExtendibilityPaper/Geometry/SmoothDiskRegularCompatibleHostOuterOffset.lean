import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterNormal
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetSmooth
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCurvature
import ExtendibilityPaper.Geometry.WorkingCollarChart

/-!
# The full outer radial strip of the actual compatible host

At every allowed inward depth, the source-valued displacement of the shared
outer sphere is the literal zero-height source occurrence at the radial
point. This is a source identity, not a claim of global physical injectivity
or an identification of the whole completion with a larger carrier.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
local notation "Φ" => F.regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb
local notation "outerBoundary" => F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb

/-- The exact original source occurrence along the entire allowed positive
outer strip. The auxiliary source height remains zero. -/
theorem regularCompatibleHostInwardOffset_outer_val
    (z : sphere F.outerBallCenter (L+b)) (t : EuclideanHalfSpace 1)
    (ht : t.val 0<regularCompatibleTameRadius d a) :
    (Ψ ⟨(outerBoundary z,t),ht⟩).val =
      (z.val-t.val 0 • ((L+b)⁻¹ • (z.val-F.outerBallCenter)),0) := by
  apply Prod.ext
  · change P (Ψ ⟨(outerBoundary z,t),ht⟩)=_
    rw [F.regularCompatibleHostInwardOffset_physical i htame hΓ ha haR hL hcover hmargin hb,
      F.regularCompatibleHostOuterBoundary_normal i htame hΓ ha haR hL hcover hmargin hb]
    rfl
  · exact F.regularCompatibleHostInwardOffset_height_zero i htame hΓ ha haR hL hcover hmargin hb
      ⟨(outerBoundary z,t),ht⟩
      (F.regularCompatibleHostOuterBoundary_height i htame hΓ ha haR hL hcover hmargin hb z)

/-- The total smooth-on-strip extension has the same literal radial source
value whenever its depth is admissible. -/
theorem regularCompatibleHostInwardOffsetExtension_outer_val
    (z : sphere F.outerBallCenter (L+b)) (t : EuclideanHalfSpace 1)
    (ht : t.val 0<regularCompatibleTameRadius d a) :
    (Φ (outerBoundary z,t)).val =
      (z.val-t.val 0 • ((L+b)⁻¹ • (z.val-F.outerBallCenter)),0) := by
  rw [F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb
    (outerBoundary z,t) ht]
  exact F.regularCompatibleHostInwardOffset_outer_val i htame hΓ ha haR hL hcover hmargin hb z t ht

/-- The radial physical coordinate stays on the corresponding inward
concentric sphere; the radius remains positive throughout the open strip. -/
theorem regularCompatibleHostInwardOffset_outer_dist
    (z : sphere F.outerBallCenter (L+b)) (t : EuclideanHalfSpace 1)
    (ht : t.val 0<regularCompatibleTameRadius d a) :
    dist (P (Ψ ⟨(outerBoundary z,t),ht⟩)) F.outerBallCenter=L+b-t.val 0 := by
  have hT : 0<L+b := by linarith
  have htt : t.val 0<L+b := ht.trans_le
    (F.regularCompatibleHost_tameRadius_le_outerRadius ha hcover hmargin hb)
  have hn : ‖z.val-F.outerBallCenter‖=L+b := by
    simpa only [mem_sphere,dist_eq_norm] using z.property
  change ‖(Ψ ⟨(outerBoundary z,t),ht⟩).val.1-F.outerBallCenter‖=_
  rw [F.regularCompatibleHostInwardOffset_outer_val i htame hΓ ha haR hL hcover hmargin hb]
  have he : z.val-t.val 0 • ((L+b)⁻¹ • (z.val-F.outerBallCenter))-F.outerBallCenter=
      (1-t.val 0/(L+b)) • (z.val-F.outerBallCenter) := by
    rw [sub_smul,one_smul,div_eq_mul_inv,smul_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by rw [sub_nonneg,div_le_one hT]; exact htt.le),hn]
  field_simp

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_outer_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_outer_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_outer_dist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
