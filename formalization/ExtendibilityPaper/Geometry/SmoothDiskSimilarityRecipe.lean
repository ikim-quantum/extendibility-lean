import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-!
# Literal recipe sets under ambient similarities

Open metric neighborhoods scale by the positive physical factor, at every
real thickness and also for empty sets. The disk interior is transported by
the actual ambient homeomorphism. These identities give the four recipe sets
and all their gate regions directly, without a linking-locus assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} (c : Ambient d) (s : ℝ) (hs : 0 < s)
  (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- Distances scale by exactly the physical similarity factor. -/
theorem ambientSimilarity_dist (x y : Ambient d) :
    dist (ambientSimilarity c s hs L x) (ambientSimilarity c s hs L y) =
      s * dist x y := by
  simp only [ambientSimilarity_apply, dist_add_left, dist_smul₀,
    Real.norm_of_nonneg hs.le, L.dist_map]

/-- Actual open thickenings scale exactly, without a sign condition on the
thickness or a nonemptiness condition on the set. -/
theorem ambientSimilarity_thickening (a : ℝ) (S : Set (Ambient d)) :
    thickening (s*a) (ambientSimilarity c s hs L '' S) =
      ambientSimilarity c s hs L '' thickening a S := by
  ext z
  obtain ⟨x,rfl⟩ := (ambientSimilarity c s hs L).surjective z
  change ambientSimilarity c s hs L x ∈ thickening (s*a) (ambientSimilarity c s hs L '' S) ↔
    ambientSimilarity c s hs L x ∈ ambientSimilarity c s hs L '' thickening a S
  constructor
  · intro hx
    obtain ⟨_,⟨y,hy,rfl⟩,hxy⟩ := mem_thickening_iff.mp hx
    rw [ambientSimilarity_dist c s hs L] at hxy
    exact ⟨x,mem_thickening_iff.mpr ⟨y,hy,(mul_lt_mul_iff_right₀ hs).mp hxy⟩,rfl⟩
  · rintro ⟨y,hy,hyx⟩
    have he : y=x := (ambientSimilarity c s hs L).injective hyx
    subst y
    obtain ⟨v,hv,hxv⟩ := mem_thickening_iff.mp hy
    refine mem_thickening_iff.mpr ⟨ambientSimilarity c s hs L v,⟨v,hv,rfl⟩,?_⟩
    rw [ambientSimilarity_dist c s hs L]
    exact (mul_lt_mul_iff_right₀ hs).mpr hxv

/-- Interior is transported by the actual similarity homeomorphism. -/
theorem ambientSimilarity_interior (S : Set (Ambient d)) :
    interior (ambientSimilarity c s hs L '' S) =
      ambientSimilarity c s hs L '' interior S :=
  ((ambientSimilarity c s hs L).toHomeomorph.image_interior S).symm

namespace SmoothDiskEmbedding

variable [NeZero d] (F : SmoothDiskEmbedding d)

/-- The physical disk interior is exactly the scaled original interior. -/
theorem similarity_interior :
    interior (F.similarity c s hs L).image =
      ambientSimilarity c s hs L '' interior F.image := by
  rw [F.similarity_image]
  exact ambientSimilarity_interior c s hs L F.image

variable (i : Fin d) (a : ℝ)

theorem similarity_configuration_B :
    ((F.similarity c s hs L).configuration i (s*a)).B =
      ambientSimilarity c s hs L '' (F.configuration i a).B := by
  change thickening (s*a) ((F.similarity c s hs L).lowerPatch i) \
      thickening (s*a) ((F.similarity c s hs L).upperPatch i) =
    ambientSimilarity c s hs L ''
      (thickening a (F.lowerPatch i) \ thickening a (F.upperPatch i))
  rw [F.similarity_lowerPatch,F.similarity_upperPatch]
  simp_rw [← ambientSimilarity_apply c s hs L]
  rw [ambientSimilarity_thickening c s hs L,ambientSimilarity_thickening c s hs L]
  exact (image_sdiff (ambientSimilarity c s hs L).injective _ _).symm

theorem similarity_configuration_C :
    ((F.similarity c s hs L).configuration i (s*a)).C =
      ambientSimilarity c s hs L '' (F.configuration i a).C := by
  rw [configuration_C,configuration_C,F.similarity_interior,F.similarity_boundary_range]
  simp_rw [← ambientSimilarity_apply c s hs L]
  rw [ambientSimilarity_thickening c s hs L]
  exact (image_sdiff (ambientSimilarity c s hs L).injective _ _).symm

theorem similarity_configuration_D :
    ((F.similarity c s hs L).configuration i (s*a)).D =
      ambientSimilarity c s hs L '' (F.configuration i a).D := by
  change thickening (s*a) ((F.similarity c s hs L).upperPatch i) \
      thickening (s*a) ((F.similarity c s hs L).lowerPatch i) =
    ambientSimilarity c s hs L ''
      (thickening a (F.upperPatch i) \ thickening a (F.lowerPatch i))
  rw [F.similarity_upperPatch,F.similarity_lowerPatch]
  simp_rw [← ambientSimilarity_apply c s hs L]
  rw [ambientSimilarity_thickening c s hs L,ambientSimilarity_thickening c s hs L]
  exact (image_sdiff (ambientSimilarity c s hs L).injective _ _).symm

theorem similarity_configuration_E :
    ((F.similarity c s hs L).configuration i (s*a)).E =
      ambientSimilarity c s hs L '' (F.configuration i a).E := by
  change thickening (s*a) ((F.similarity c s hs L).lowerPatch i) ∩
      thickening (s*a) ((F.similarity c s hs L).upperPatch i) =
    ambientSimilarity c s hs L ''
      (thickening a (F.lowerPatch i) ∩ thickening a (F.upperPatch i))
  rw [F.similarity_lowerPatch,F.similarity_upperPatch]
  simp_rw [← ambientSimilarity_apply c s hs L]
  rw [ambientSimilarity_thickening c s hs L,ambientSimilarity_thickening c s hs L]
  exact (image_inter (ambientSimilarity c s hs L).injective).symm

theorem similarity_configuration_support :
    ((F.similarity c s hs L).configuration i (s*a)).support =
      ambientSimilarity c s hs L '' (F.configuration i a).support := by
  simp only [MicroRecipe.Configuration.support,F.similarity_configuration_B,
    F.similarity_configuration_C,F.similarity_configuration_D,
    F.similarity_configuration_E,image_union]

theorem similarity_configuration_input :
    ((F.similarity c s hs L).configuration i (s*a)).input =
      ambientSimilarity c s hs L '' (F.configuration i a).input := by
  simp only [MicroRecipe.Configuration.input,F.similarity_configuration_B,
    F.similarity_configuration_E,image_union]

theorem similarity_configuration_output :
    ((F.similarity c s hs L).configuration i (s*a)).output =
      ambientSimilarity c s hs L '' (F.configuration i a).output := by
  simp only [MicroRecipe.Configuration.output,F.similarity_configuration_B,
    F.similarity_configuration_C,image_union]

theorem similarity_configuration_discardedSide :
    ((F.similarity c s hs L).configuration i (s*a)).discardedSide =
      ambientSimilarity c s hs L '' (F.configuration i a).discardedSide := by
  simp only [MicroRecipe.Configuration.discardedSide,F.similarity_configuration_D,
    F.similarity_configuration_E,image_union]

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ambientSimilarity_dist,
      ``ExtendibilityPaper.Geometry.ambientSimilarity_thickening,
      ``ExtendibilityPaper.Geometry.ambientSimilarity_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_B,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_D,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_E,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_support,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_input,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_output,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_configuration_discardedSide] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
