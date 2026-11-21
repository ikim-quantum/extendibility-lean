import ExtendibilityPaper.Geometry.SmoothDiskSimilarityRecipe

/-!
# Actual core and support homeomorphisms under similarities

The homeomorphisms are restrictions of the physical ambient similarity, with
the exact image identities already proved for the recipe. No tameness or
positivity assumption on the recipe thickness is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (c : Ambient d) (s : ℝ) (hs : 0 < s)
  (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (i : Fin d) (a : ℝ)

/-- Restriction of the actual ambient similarity to the literal core `C`. -/
def similarity_coreHomeomorph : (F.configuration i a).C ≃ₜ
    ((F.similarity c s hs L).configuration i (s*a)).C :=
  ((ambientSimilarity c s hs L).toHomeomorph.image (F.configuration i a).C).trans
    (Homeomorph.setCongr (F.similarity_configuration_C c s hs L i a).symm)

@[simp] theorem similarity_coreHomeomorph_apply (x : (F.configuration i a).C) :
    (F.similarity_coreHomeomorph c s hs L i a x).val = c + s • L x.val := rfl

@[simp] theorem similarity_coreHomeomorph_symm_apply
    (x : ((F.similarity c s hs L).configuration i (s*a)).C) :
    ((F.similarity_coreHomeomorph c s hs L i a).symm x).val =
      L.symm (s⁻¹ • (x.val-c)) := rfl

/-- Restriction of the actual ambient similarity to the whole BCDE support. -/
def similarity_supportHomeomorph : (F.configuration i a).support ≃ₜ
    ((F.similarity c s hs L).configuration i (s*a)).support :=
  ((ambientSimilarity c s hs L).toHomeomorph.image (F.configuration i a).support).trans
    (Homeomorph.setCongr (F.similarity_configuration_support c s hs L i a).symm)

@[simp] theorem similarity_supportHomeomorph_apply (x : (F.configuration i a).support) :
    (F.similarity_supportHomeomorph c s hs L i a x).val = c + s • L x.val := rfl

@[simp] theorem similarity_supportHomeomorph_symm_apply
    (x : ((F.similarity c s hs L).configuration i (s*a)).support) :
    ((F.similarity_supportHomeomorph c s hs L i a).symm x).val =
      L.symm (s⁻¹ • (x.val-c)) := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_coreHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_coreHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_coreHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_supportHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_supportHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_supportHomeomorph_symm_apply] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
