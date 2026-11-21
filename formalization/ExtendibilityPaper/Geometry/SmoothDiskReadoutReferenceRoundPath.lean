import ExtendibilityPaper.Geometry.SmoothRoundifiableReferenceRebase
import ExtendibilityPaper.Geometry.SmoothDiskReadoutRoundRelativePath
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceScale

/-! # Round-terminal paths starting at the literal readout references

The upper and lower references are the actual common-scale references of the
readout sources. Their complete closed collars and the original source maps
are retained. Each ambient motion is chosen before the outer radius.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameRelative
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4)

/-- The SAME prescribed ambient roundification admits a relative path based
at the literal upper readout reference, for every sufficiently large outer radius. -/
theorem smoothedUpperReadoutReferenceCommonScale_roundPaths :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      H 1 '' {z | patchReadoutFunction (F.upperPatch i) a ha z ≤ 2*a/4} =
        closedBall F.outerBallCenter (regularCompatibleTameRadius d a) ∧
      H 1 '' {z | patchReadoutFunction (F.upperPatch i) a ha z < 2*a/4} =
        ball F.outerBallCenter (regularCompatibleTameRadius d a) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ ball F.outerBallCenter L → H t x = x) ∧
        4*regularCompatibleTameRadius d a < L ∧
        ∀ (hL : 0 < L) (depth : ℝ) (hdepth : 0 ≤ depth)
          (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
          (hmargin : a/256 ≤ depth),
          letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
          let ref := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
          ∃ q₁ : Region ref, ∃ γ : Path (Region.basePoint ref) q₁,
            (∀ x, q₁.val.f.map x = H 1 x.val) ∧
            (∀ u x, L-regularCompatibleTameRadius d a ≤ dist x.val F.outerBallCenter →
              (γ u).val.f.map x = x.val) := by
  obtain ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,hall⟩ :=
    (F.smoothedUpperReadout_roundRelativePaths i htame hΓ ha haR F.outerBallCenter).for_inclusion_reference
  refine ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hfix,hQL,hpath⟩ := hall L hLL
  refine ⟨hfix,hQL,?_⟩
  intro hL depth hdepth hcover hmargin
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let ref := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  have hb : ∀ x, ref.base.f.map x = x.val := fun _ => rfl
  exact (hpath hL
    (F.patchReadout_hole_subset_outerBall (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
      (F.upperPatch_subset_image i) ha hdepth hcover) ref hb).2

/-- The SAME prescribed ambient roundification admits a relative path based
at the literal lower readout reference, for every sufficiently large outer radius. -/
theorem smoothedLowerReadoutReferenceCommonScale_roundPaths :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      H 1 '' {z | patchReadoutFunction (F.lowerPatch i) a ha z ≤ 2*a/4} =
        closedBall F.outerBallCenter (regularCompatibleTameRadius d a) ∧
      H 1 '' {z | patchReadoutFunction (F.lowerPatch i) a ha z < 2*a/4} =
        ball F.outerBallCenter (regularCompatibleTameRadius d a) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ ball F.outerBallCenter L → H t x = x) ∧
        4*regularCompatibleTameRadius d a < L ∧
        ∀ (hL : 0 < L) (depth : ℝ) (hdepth : 0 ≤ depth)
          (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
          (hmargin : a/256 ≤ depth),
          letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
          letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
          let ref := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
          ∃ q₁ : Region ref, ∃ γ : Path (Region.basePoint ref) q₁,
            (∀ x, q₁.val.f.map x = H 1 x.val) ∧
            (∀ u x, L-regularCompatibleTameRadius d a ≤ dist x.val F.outerBallCenter →
              (γ u).val.f.map x = x.val) := by
  obtain ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,hall⟩ :=
    (F.smoothedLowerReadout_roundRelativePaths i htame hΓ ha haR F.outerBallCenter).for_inclusion_reference
  refine ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hfix,hQL,hpath⟩ := hall L hLL
  refine ⟨hfix,hQL,?_⟩
  intro hL depth hdepth hcover hmargin
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let ref := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  have hb : ∀ x, ref.base.f.map x = x.val := fun _ => rfl
  exact (hpath hL
    (F.patchReadout_hole_subset_outerBall (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
      (F.lowerPatch_subset_image i) ha hdepth hcover) ref hb).2

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_roundPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_roundPaths] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
