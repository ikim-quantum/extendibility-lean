import ExtendibilityPaper.Geometry.SmoothDiskThinHoleRelativeShrink
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHoles

/-! # Relative shrinking of the actual regular compatible holes

For each tame disk and coordinate equator, a positive width threshold and
an outer ball are chosen before the hole width or final target size. Every
compatible hole below that threshold has an actual relative tame shrinking
path on its original source, fixing a full closed outer collar. Smoothness,
regularity, and thin-neighborhood containment are proved for the specified
compatible function. The threshold can depend on the disk; the endpoint is
small, without any assertion that it is round.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry
open RoundBall TameRelative

namespace SmoothHoledBall

/-- An actual shrinking path for the original scalar-defined holed source.
The initial reference has the entire closed outer collar; the terminal
physical immersion is an ambient diffeomorphism applied to the original
inclusion. The regularity and all geometric objects are conclusions. -/
def HasRelativeShrink {d : ℕ} [NeZero d] (g : Ambient d → ℝ) (w : ℝ)
    (c : Ambient d) (L : ℝ) (hL : 0<L) (pole : Ambient d) : Prop :=
  ∃ hg : ContDiff ℝ ∞ g, ∃ hreg : ∀ z, g z=w → 0<‖fderiv ℝ g z‖,
    ∃ hhole : {z | g z≤w} ⊆ ball c L,
      let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
      letI := sourceChartedSpace hg hL hhole reg₀
      letI := boundaryChartedSpace hg hL hhole reg₀
      letI := source_isManifold hg hL hhole reg₀
      letI := boundary_isManifold hg hL hhole reg₀
      ∀ ε : ℝ, 0<ε →
      ∃ e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        e '' {z | g z≤w} ⊆ ball pole ε ∧
        ∃ r : ℝ, 0<r ∧ r<L ∧
          ∃ ref : Reference (immersedRegion hg hL hhole reg₀).boundary r
              (outerBoundary g w c L),
            ref.base.f=immersedRegion hg hL hhole reg₀ ∧
            (fun x : Source g w c L => x.val) '' ref.collar.region =
              {x : Ambient d | L-r≤dist x c ∧ dist x c≤L} ∧
            ∃ q₁ : Region ref, (∀ x, q₁.val.f.map x=e x.val) ∧
              Nonempty (Path (Region.basePoint ref) q₁)

end SmoothHoledBall

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

theorem regularCompatibleUpperHole_subset_three_halves {w : ℝ} (hw : 0<w) :
    F.regularCompatibleUpperHole i w hw ⊆ thickening (3*w/2) (F.upperPatch i) :=
  F.compatibleUpperHoleAtRadius_subset_three_halves i _ _
    (CompatibleSmoothingScale.budgets hw).1

theorem regularCompatibleLowerHole_subset_three_halves {w : ℝ} (hw : 0<w) :
    F.regularCompatibleLowerHole i w hw ⊆ thickening (3*w/2) (F.lowerPatch i) :=
  F.compatibleLowerHoleAtRadius_subset_three_halves i _ _
    (CompatibleSmoothingScale.budgets hw).1

variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

include htame hΓ in
/-- The actual upper compatible hole admits a relative tame shrinking path
at every sufficiently small width. Both the threshold and outer ball precede
the choice of width and of final physical size. -/
theorem exists_regularCompatibleUpperHole_relative_shrink (c : Ambient d) :
    ∃ w₀ : ℝ, 0<w₀ ∧ w₀≤R/8 ∧ ∃ L : ℝ, ∃ hL : 0<L,
      ∀ (w : ℝ) (hw : 0<w), w≤w₀ →
        SmoothHoledBall.HasRelativeShrink (F.regularCompatibleUpperFunction i w hw)
          w c L hL (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩ := htame
  have htame : F.IsTameBoundary R := ⟨hR,normal,hc,hTube⟩
  obtain ⟨δ,hδ,L,hL,hshrink⟩ := F.exists_thinHole_relative_shrink normal
    (EuclideanSpace.single i 1) (by simp) hR hc hTube c
  let w₀ := min (R/8) (2*δ/3)
  have hw₀ : 0<w₀ := lt_min (by positivity) (by positivity)
  refine ⟨w₀,hw₀,min_le_left _ _,L,hL,?_⟩
  intro w hw hww₀
  have hwR : w≤R/8 := hww₀.trans (min_le_left _ _)
  have hδw : 3*w/2≤δ := by
    have hwδ : w≤2*δ/3 := hww₀.trans (min_le_right _ _)
    linarith
  have hreg : ∀ z, F.regularCompatibleUpperFunction i w hw z=w →
      0<‖fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z‖ := by
    intro z hz
    have := F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz
    linarith
  have hpatch : F.upperPatch i =
      F.boundaryMap '' {x : Boundary d | 0≤⟪EuclideanSpace.single i 1,x.val⟫_ℝ} := by
    change F.boundaryMap '' upperHemisphere i = _
    congr 1
    ext x
    simp [upperHemisphere,EuclideanSpace.inner_single_left]
  have hthin := (F.regularCompatibleUpperHole_subset_three_halves i hw).trans
    ((thickening_subset_cthickening _ _).trans (cthickening_mono hδw _))
  rw [hpatch] at hthin
  exact ⟨F.contDiff_regularCompatibleUpperFunction i w hw,hreg,
    hshrink _ w (F.contDiff_regularCompatibleUpperFunction i w hw) hreg hthin⟩

include htame hΓ in
/-- The symmetric lower compatible hole has the same actual shrinking
conclusion, with its own disk-dependent threshold and fixed outer ball. -/
theorem exists_regularCompatibleLowerHole_relative_shrink (c : Ambient d) :
    ∃ w₀ : ℝ, 0<w₀ ∧ w₀≤R/8 ∧ ∃ L : ℝ, ∃ hL : 0<L,
      ∀ (w : ℝ) (hw : 0<w), w≤w₀ →
        SmoothHoledBall.HasRelativeShrink (F.regularCompatibleLowerFunction i w hw)
          w c L hL (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩ := htame
  have htame : F.IsTameBoundary R := ⟨hR,normal,hc,hTube⟩
  obtain ⟨δ,hδ,L,hL,hshrink⟩ := F.exists_thinHole_relative_shrink normal
    (-EuclideanSpace.single i 1) (by simp) hR hc hTube c
  let w₀ := min (R/8) (2*δ/3)
  have hw₀ : 0<w₀ := lt_min (by positivity) (by positivity)
  refine ⟨w₀,hw₀,min_le_left _ _,L,hL,?_⟩
  intro w hw hww₀
  have hwR : w≤R/8 := hww₀.trans (min_le_left _ _)
  have hδw : 3*w/2≤δ := by
    have hwδ : w≤2*δ/3 := hww₀.trans (min_le_right _ _)
    linarith
  have hreg : ∀ z, F.regularCompatibleLowerFunction i w hw z=w →
      0<‖fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z‖ := by
    intro z hz
    have := F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz
    linarith
  have hpatch : F.lowerPatch i =
      F.boundaryMap '' {x : Boundary d | 0≤⟪-EuclideanSpace.single i 1,x.val⟫_ℝ} := by
    change F.boundaryMap '' lowerHemisphere i = _
    congr 1
    ext x
    simp [lowerHemisphere,EuclideanSpace.inner_single_left]
  have hthin := (F.regularCompatibleLowerHole_subset_three_halves i hw).trans
    ((thickening_subset_cthickening _ _).trans (cthickening_mono hδw _))
  rw [hpatch] at hthin
  exact ⟨F.contDiff_regularCompatibleLowerFunction i w hw,hreg,
    hshrink _ w (F.contDiff_regularCompatibleLowerFunction i w hw) hreg hthin⟩

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.HasRelativeShrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHole_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHole_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUpperHole_relative_shrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleLowerHole_relative_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
