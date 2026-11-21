import ExtendibilityPaper.Geometry.NormalizedReplacementCoreInclusion
import ExtendibilityPaper.Geometry.RoundedLensSupportInclusionNormalized
import ExtendibilityPaper.Geometry.NormalizedReplacementTopology

/-! The actual normalized smooth replacement satisfies all four exact region
inclusions at once. The constant is dimension-only and the disk is chosen
before the later thickness. The original open thickenings remain unchanged.
The separate physical-coordinate and linking-degree frontends, and the
mixed-boundary topology of BC/CD, are not asserted by this module. -/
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

/-- All four manuscript order inclusions for the SAME explicit disk. -/
theorem configuration_stronger {a : ℝ} (ha : 0<a)
    (hat : a≤smoothedReplacementConstant d*t) :
    Configuration.Stronger ((F).configuration (Fin.last d) a)
      (rawConfiguration d t f g hf hg) := by
  refine ⟨?_,?_,configuration_core_subset d t ht ht1 f g hf hg hfg horder hat,
    configuration_support_subset d t ht ht1 f g hf hg hfg horder ha hat⟩
  · simpa only [rawConfiguration,Configuration.fromRegions_input] using
      configuration_input_subset d t ht ht1 f g hf hg hfg horder hat
  · simpa only [rawConfiguration,Configuration.fromRegions_discardedSide] using
      configuration_discardedSide_subset d t ht ht1 f g hf hg hfg horder hat

/-- Tameness, equator reach, exact comparison and the two unambiguous ball
types, simultaneously for every admissible thickness after constructing F. -/
theorem replacement_configuration_spec :
    (F).IsTameBoundary (2*smoothedReplacementConstant d*t) ∧
    HasReach ((F).equator (Fin.last d)) (2*smoothedReplacementConstant d*t) ∧
    ∀a, 0<a → a≤smoothedReplacementConstant d*t →
      Configuration.Stronger ((F).configuration (Fin.last d) a)
        (rawConfiguration d t f g hf hg) ∧
      Nonempty (RoundBall.Source (d+1) ≃ₜ ((F).configuration (Fin.last d) a).C) ∧
      Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ ((F).configuration (Fin.last d) a).support) := by
  refine ⟨replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder,
    replacementDiskEmbedding_equator_hasReach d t ht ht1 f g hf hg hfg horder,?_⟩
  intro a ha hat
  exact ⟨configuration_stronger d t ht ht1 f g hf hg hfg horder ha hat,
    configuration_ball_topology d t ht ht1 f g hf hg hfg horder ha hat⟩

end ExtendibilityPaper.Geometry.NormalizedSmoothReplacement

namespace ExtendibilityPaper.Geometry
open MicroRecipe SmoothedRoundedLens NormalizedSmoothReplacement
/-- The positive constant is chosen before the raw maps and scales. There
is no supplied replacement disk, reach bound, comparison or interior proof. -/
theorem exists_uniform_normalized_replacement (d : ℕ) :
    ∃c:ℝ, 0<c ∧ ∀ (t:ℝ), 0<t → t≤1 →
      ∀ (f g : Ambient d → Ambient d × ℝ)
      (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
      (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)),
      EqOn f g (sphere (0:Ambient d) 1) →
      (∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
        diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z) →
      ∃F : SmoothDiskEmbedding (d+1),
        F.IsTameBoundary (2*c*t) ∧ HasReach (F.equator (Fin.last d)) (2*c*t) ∧
        ∀a, 0<a → a≤c*t →
          Configuration.Stronger (F.configuration (Fin.last d) a) (rawConfiguration d t f g hf hg) ∧
          Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) a).C) ∧
          Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) a).support) := by
  refine ⟨smoothedReplacementConstant d,smoothedReplacementConstant_pos d,?_⟩
  intro t ht ht1 f g hf hg hfg horder
  exact ⟨replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder,
    replacement_configuration_spec d t ht ht1 f g hf hg hfg horder⟩
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_stronger,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.replacement_configuration_spec,
      ``ExtendibilityPaper.Geometry.exists_uniform_normalized_replacement] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
