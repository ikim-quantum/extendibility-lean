import ExtendibilityPaper.Geometry.RoundedLensSupportInclusionActual
import ExtendibilityPaper.Geometry.NormalizedRawRecipe

/-! # Exact support inclusion for the actual replacement configuration

The quantitative graph-coordinate inclusion is transported through the
actual ambient isometry and the constructed disk's literal image identities.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry

/-- Open metric neighborhoods commute exactly with a surjective isometry,
including empty sets and all real radii. -/
theorem isometryEquiv_image_thickening {E F : Type*} [MetricSpace E] [MetricSpace F]
    (e : E ≃ᵢ F) (a : ℝ) (S : Set E) :
    e '' thickening a S=thickening a (e '' S) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨e z,⟨z,hz,rfl⟩,by simpa only [e.dist_eq] using hd⟩
  · intro hy
    obtain ⟨z,⟨w,hw,rfl⟩,hd⟩ := mem_thickening_iff.mp hy
    refine ⟨e.symm y,mem_thickening_iff.mpr ⟨w,hw,?_⟩,e.apply_symm_apply y⟩
    rw [← e.dist_eq,e.apply_symm_apply]
    exact hd

namespace NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens
variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d×ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder

/-- The support of the SAME actual replacement configuration is contained
in the literal original four-region support, at every permitted thickness. -/
theorem configuration_support_subset {a : ℝ} (ha : 0<a) (hat : a≤smoothedReplacementConstant d*t) :
    ((F).configuration (Fin.last d) a).support ⊆ (rawConfiguration d t f g hf hg).support := by
  let hρ : 0<t/32 := by positivity
  let K := smoothedRoundedLens d (t/32) hρ f g hf hg (t/32) (t/4)
  let L := {p | smoothedRoundedLensFunction d (t/32) hρ f g hf hg (t/32) (t/4) p=0}
  let e := (ambientEquiv d).toIsometryEquiv
  have himage : (F).image=e '' K := by
    unfold replacementDiskEmbedding
    rw [diskEmbedding_image]
    exact (source_image d (t/32) hρ f g hf hg (t/32) (t/4)).symm
  have hboundary : range (F).boundaryMap=e '' L := by
    unfold replacementDiskEmbedding
    rw [diskEmbedding_boundary_range]
    exact (boundary_image d (t/32) hρ f g hf hg (t/32) (t/4)).symm
  rw [SmoothDiskEmbedding.configuration_support]
  apply (union_subset_union interior_subset (Subset.refl _)).trans
  rw [himage,hboundary,← isometryEquiv_image_thickening e,← image_union,
    rawConfiguration_support,union_assoc,← thickening_union,rawPatches_union d f g hfg]
  change e '' (K ∪ thickening a L) ⊆
    e '' rawGraphInterior hf hg ∪ thickening t
      (e '' (WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1)))
  rw [← isometryEquiv_image_thickening e,← image_union]
  exact image_mono (normalizedRoundedLens_support_subset_original hf hg hfg horder ht ha hat)

end NormalizedSmoothReplacement
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.isometryEquiv_image_thickening,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_support_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
