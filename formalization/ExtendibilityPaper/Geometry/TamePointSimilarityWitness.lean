import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.TameParameterCollar
import ExtendibilityPaper.Geometry.WorkingCollarSimilarity

/-! # Actual completed witness images under physical similarities

The same source labels are retained by the explicit collar homeomorphism.
Physical positions are transported by the given similarity; no identification
of distinct source occurrences or quantum tensor factors is made here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (c : Ambient d) (s : ℝ) (hs : 0<s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)
variable (p : Point b R)

/-- Pointwise equality on the entire actual completion, including the seam. -/
theorem similarity_completedMap (a : ℝ) (z : Completion b a) :
    (similarity c s hs L p).completedMap (s*a) (scaleHomeomorph b s hs a z) =
      c+s • L (p.completedMap a z) := by
  obtain ⟨z,rfl⟩ := cover_surjective b a z
  cases z with
  | inl x =>
    simp only [cover,Sum.elim_inl,scaleHomeomorph_original,completedMap_original,similarity_map]
  | inr q =>
    simp only [cover,Sum.elim_inr,scaleHomeomorph_outer,completedMap_outer,similarity_map,
      similarity_normal_map,scaleDepthHomeomorph_val,map_sub,map_smul,smul_sub,smul_smul]
    abel

/-- Every source subset has exactly its similarity image after the same
explicit source-coordinate change. -/
theorem similarity_completedMap_image (a : ℝ) (S : Set (Completion b a)) :
    (similarity c s hs L p).completedMap (s*a) '' (scaleHomeomorph b s hs a '' S) =
      (fun x => c+s • L x) '' (p.completedMap a '' S) := by
  rw [image_image,image_image]
  congr 1
  funext z
  exact similarity_completedMap c s hs L p a z

theorem similarity_completedMap_range (a : ℝ) :
    range ((similarity c s hs L p).completedMap (s*a)) =
      (fun x => c+s • L x) '' range (p.completedMap a) := by
  have h := similarity_completedMap_image c s hs L p a univ
  simpa only [image_univ,(scaleHomeomorph b s hs a).surjective.range_eq] using h

theorem similarity_completedMap_visible_image (a : ℝ) :
    (similarity c s hs L p).completedMap (s*a) '' visibleRegion b (s*a) =
      (fun x => c+s • L x) '' (p.completedMap a '' visibleRegion b a) := by
  rw [← scaleHomeomorph_image_visibleRegion b s hs a]
  exact similarity_completedMap_image c s hs L p a (visibleRegion b a)

/-- The strict outer cutoff scales strictly, with no boundary points added. -/
theorem similarity_completedMap_witness_image (a w : ℝ) :
    (similarity c s hs L p).completedMap (s*a) '' witnessRegion b (s*a) (s*w) =
      (fun x => c+s • L x) '' (p.completedMap a '' witnessRegion b a w) := by
  rw [← scaleHomeomorph_image_witnessRegion b s hs a w]
  exact similarity_completedMap_image c s hs L p a (witnessRegion b a w)

/-- Selected witnesses retain exactly the same boundary-label set K. Their
physical images move by the similarity; physical stationarity is not claimed. -/
theorem similarity_completedMap_selectedWitness_image (a : ℝ) (K : Set N) (w : ℝ) :
    (similarity c s hs L p).completedMap (s*a) '' selectedWitnessRegion b (s*a) K (s*w) =
      (fun x => c+s • L x) '' (p.completedMap a '' selectedWitnessRegion b a K w) := by
  rw [← scaleHomeomorph_image_selectedWitnessRegion b s hs a K w]
  exact similarity_completedMap_image c s hs L p a (selectedWitnessRegion b a K w)

/-- Actual witness containment transports to the corresponding physical
domain image, without changing the original host condition. -/
theorem similarity_completedMap_witness_subset (a w : ℝ) {Ω : Set (Ambient d)}
    (hΩ : p.completedMap a '' witnessRegion b a w ⊆ Ω) :
    (similarity c s hs L p).completedMap (s*a) '' witnessRegion b (s*a) (s*w) ⊆
      (fun x => c+s • L x) '' Ω := by
  rw [similarity_completedMap_witness_image]
  exact image_mono hΩ

theorem similarity_completedMap_selectedWitness_subset (a : ℝ) (K : Set N) (w : ℝ)
    {Ω : Set (Ambient d)} (hΩ : p.completedMap a '' selectedWitnessRegion b a K w ⊆ Ω) :
    (similarity c s hs L p).completedMap (s*a) '' selectedWitnessRegion b (s*a) K (s*w) ⊆
      (fun x => c+s • L x) '' Ω := by
  rw [similarity_completedMap_selectedWitness_image]
  exact image_mono hΩ

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_range,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_visible_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_witness_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_selectedWitness_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_witness_subset,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_selectedWitness_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
