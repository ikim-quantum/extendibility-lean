import ExtendibilityPaper.Geometry.NormalizedRawRecipe
import ExtendibilityPaper.Geometry.RawCoreRoundedInclusion
import ExtendibilityPaper.Geometry.RawGraphLensTopology

/-! The original deep core lies in the interior of the same constructed
normalized smooth disk. All coordinates use the literal last-coordinate split. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens
variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder

/-- Strict negativity gives actual topological interior, not only membership
in the closed disk image. -/
theorem strict_sublevel_subset_interior :
    {x | euclideanFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) x<0} ⊆
      interior (F).image := by
  have hop : IsOpen {x | euclideanFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) x<0} := isOpen_lt
    (euclideanFunction_contDiff d (t/32) (by positivity) f g hf hg (t/32) (t/4)).continuous
    continuous_const
  have hsub : {x | euclideanFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) x<0} ⊆
      (F).image := by
    unfold replacementDiskEmbedding
    rw [diskEmbedding_image]
    intro x hx
    change euclideanFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) x<0 at hx
    change euclideanFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) x≤0
    exact hx.le
  exact interior_maximal hsub hop

/-- The Euclidean image of the literal raw core is inside the actual
replacement disk, with no degree or separation hypothesis. -/
theorem raw_core_image_subset_interior :
    ambientEquiv d '' (rawGraphInterior hf hg \ thickening t (rawSheetUnion f g)) ⊆
      interior (F).image := by
  rintro x ⟨p,⟨hp,hfar⟩,rfl⟩
  apply strict_sublevel_subset_interior d t ht ht1 f g hf hg hfg horder
  have hh := raw_core_mem_rounded_strict hf hg hfg ht ht1 hp.1 hp.2.1 hp.2.2 hfar
  change smoothedRoundedLensFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4)
    ((ambientEquiv d).symm (ambientEquiv d p))<0
  rw [(ambientEquiv d).symm_apply_apply]
  exact hh

/-- The old literal configuration core is inside the new disk interior. -/
theorem configuration_core_subset_interior :
    (rawConfiguration d t f g hf hg).C ⊆ interior (F).image := by
  rintro x ⟨⟨p,hp,hpx⟩,hfar⟩
  subst x
  apply raw_core_image_subset_interior d t ht ht1 f g hf hg hfg horder
  refine ⟨p,⟨hp,?_⟩,rfl⟩
  intro hbad
  obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hbad
  have hq' : ambientEquiv d q∈rawLowerPatch d f g∪rawUpperPatch d f g := by
    rw [rawPatches_union d f g hfg]
    refine ⟨q,?_,rfl⟩
    rcases hq with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · exact ⟨f v,Or.inl ⟨v,hv,rfl⟩,rfl⟩
    · exact ⟨g v,Or.inr ⟨v,hv,rfl⟩,rfl⟩
  have hd' : dist (ambientEquiv d p) (ambientEquiv d q)<t := by
    rwa [(ambientEquiv d).dist_map]
  apply hfar
  rcases hq' with hq' | hq'
  · exact Or.inl (mem_thickening_iff.mpr ⟨_,hq',hd'⟩)
  · exact Or.inr (mem_thickening_iff.mpr ⟨_,hq',hd'⟩)

/-- Exact core inclusion for the same constructed replacement and all
allowed thicknesses, retaining the original open-neighborhood conventions. -/
theorem configuration_core_subset {a : ℝ} (ha : a≤smoothedReplacementConstant d*t) :
    (rawConfiguration d t f g hf hg).C ⊆ ((F).configuration (Fin.last d) a).C := by
  intro x hx
  refine ⟨configuration_core_subset_interior d t ht ht1 f g hf hg hfg horder hx,?_⟩
  intro hbad
  apply hx.2
  rcases hbad with hl | hu
  · exact Or.inl (configuration_input_subset d t ht ht1 f g hf hg hfg horder ha (by simpa only [SmoothDiskEmbedding.configuration_input] using hl))
  · exact Or.inr (configuration_discardedSide_subset d t ht ht1 f g hf hg hfg horder ha (by simpa only [SmoothDiskEmbedding.configuration_discardedSide] using hu))

end ExtendibilityPaper.Geometry.NormalizedSmoothReplacement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawConfiguration,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.raw_core_image_subset_interior,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_core_subset_interior,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_core_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
