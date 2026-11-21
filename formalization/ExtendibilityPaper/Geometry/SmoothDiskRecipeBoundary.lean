import ExtendibilityPaper.Geometry.SmoothDiskWitnessDomains
import ExtendibilityPaper.Geometry.MicroRecipeGate
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Exact boundary conventions for the two recipe readouts

The literal `BC` and `CD` regions are differences of open neighborhoods.
They are closed relative to the open support, and equal their compact
closures with the support frontier deleted. This does not assert that
either literal region is an open or closed ball. Already in dimension one
the corresponding regions are half-open intervals.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry

/-- An open set minus an open set retains exactly the points of its closure
away from the frontier of the containing open set. -/
theorem open_sdiff_eq_closure_sdiff_frontier {X : Type*} [TopologicalSpace X]
    {O U : Set X} (hO : IsOpen O) (hU : IsOpen U) :
    O\U=closure (O\U)\frontier O := by
  have houter : closure (O\U)⊆closure O := closure_mono sdiff_subset
  have havoid : closure (O\U)⊆Uᶜ := closure_minimal (fun _ hx => hx.2) hU.isClosed_compl
  rw [frontier,hO.interior_eq]
  ext x
  constructor
  · intro hx
    exact ⟨subset_closure hx,fun h => h.2 hx.1⟩
  · rintro ⟨hx,hnot⟩
    have hxO : x∈O := by
      by_contra h
      exact hnot ⟨houter hx,h⟩
    exact ⟨hxO,havoid hx⟩

/-- A compact readout can be assembled from the exterior and the actual
closure of its half-open cap. No extra boundary sheet is added to that cap. -/
theorem closed_sdiff_eq_outer_union_closure {X : Type*} [TopologicalSpace X]
    {K O U : Set X} (hK : IsClosed K) (hU : IsOpen U)
    (hUO : U⊆O) (hOK : O⊆K) :
    K\U=(K\O)∪closure (O\U) := by
  have hclK : closure (O\U)⊆K := closure_minimal (sdiff_subset.trans hOK) hK
  have hclU : closure (O\U)⊆Uᶜ := closure_minimal (fun _ hx => hx.2) hU.isClosed_compl
  ext x
  constructor
  · intro hx
    by_cases hxO : x∈O
    · exact Or.inr (subset_closure ⟨hxO,hx.2⟩)
    · exact Or.inl ⟨hx.1,hxO⟩
  · rintro (hx | hx)
    · exact ⟨hx.1,fun hu => hx.2 (hUO hu)⟩
    · exact ⟨hclK hx,hclU hx⟩

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The exact `BC` region removes the open upper-patch neighborhood from
the open whole-disk neighborhood. -/
theorem configuration_output_eq_thickening_sdiff {a : ℝ} (ha : 0<a) :
    (F.configuration i a).output=thickening a F.image\thickening a (F.upperPatch i) := by
  rw [MicroRecipe.Configuration.output_eq_support_sdiff_discardedSide,
    F.configuration_support_eq_thickening i ha,F.configuration_discardedSide]

/-- Symmetric exact formula for the literal `CD` region. -/
theorem configuration_CD_eq_thickening_sdiff {a : ℝ} (ha : 0<a) :
    (F.configuration i a).C ∪ (F.configuration i a).D=
      thickening a F.image\thickening a (F.lowerPatch i) := by
  rw [← F.configuration_support_eq_thickening i ha]
  ext x
  simp only [MicroRecipe.Configuration.support,configuration,mem_union,mem_sdiff,mem_inter_iff]
  tauto

/-- `BC` is its actual closure with the outer support frontier deleted. -/
theorem configuration_output_eq_closure_sdiff_frontier {a : ℝ} (ha : 0<a) :
    (F.configuration i a).output=closure (F.configuration i a).output\
      frontier (thickening a F.image) := by
  rw [F.configuration_output_eq_thickening_sdiff i ha]
  exact open_sdiff_eq_closure_sdiff_frontier isOpen_thickening isOpen_thickening

/-- The same relative-closure identity holds for `CD`. -/
theorem configuration_CD_eq_closure_sdiff_frontier {a : ℝ} (ha : 0<a) :
    (F.configuration i a).C ∪ (F.configuration i a).D=
      closure ((F.configuration i a).C ∪ (F.configuration i a).D)\
        frontier (thickening a F.image) := by
  rw [F.configuration_CD_eq_thickening_sdiff i ha]
  exact open_sdiff_eq_closure_sdiff_frontier isOpen_thickening isOpen_thickening

/-- Compactness belongs to the actual closure, without adding any extra
points from a closed-buffer set difference. -/
theorem isCompact_closure_configuration_output {a : ℝ} (ha : 0<a) :
    IsCompact (closure (F.configuration i a).output) := by
  apply (F.isCompact_image.cthickening (r := a)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_cthickening
  rw [F.configuration_output_eq_thickening_sdiff i ha]
  exact sdiff_subset.trans (thickening_subset_cthickening a F.image)

/-- The actual closure of `CD` is compact as well. -/
theorem isCompact_closure_configuration_CD {a : ℝ} (ha : 0<a) :
    IsCompact (closure ((F.configuration i a).C ∪ (F.configuration i a).D)) := by
  apply (F.isCompact_image.cthickening (r := a)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_cthickening
  rw [F.configuration_CD_eq_thickening_sdiff i ha]
  exact sdiff_subset.trans (thickening_subset_cthickening a F.image)

/-- The upper-complement readout is the outer shell with the actual closed
`BC` cap attached. This is an exact set identity, not an annulus assertion. -/
theorem upperComplement_eq_outerShell_union_closure_output {a : ℝ} (ha : 0<a)
    (X₀ : Set (Ambient d)) (hX : IsClosed X₀) (hcover : thickening a F.image⊆X₀) :
    F.upperComplement i X₀ a=F.outerShell X₀ a∪closure (F.configuration i a).output := by
  rw [F.configuration_output_eq_thickening_sdiff i ha]
  exact closed_sdiff_eq_outer_union_closure hX isOpen_thickening
    (thickening_subset_of_subset a (F.upperPatch_subset_image i)) hcover

/-- The symmetric attachment identity uses the actual closed `CD` cap. -/
theorem lowerComplement_eq_outerShell_union_closure_CD {a : ℝ} (ha : 0<a)
    (X₀ : Set (Ambient d)) (hX : IsClosed X₀) (hcover : thickening a F.image⊆X₀) :
    F.lowerComplement i X₀ a=F.outerShell X₀ a∪
      closure ((F.configuration i a).C∪(F.configuration i a).D) := by
  rw [F.configuration_CD_eq_thickening_sdiff i ha]
  exact closed_sdiff_eq_outer_union_closure hX isOpen_thickening
    (thickening_subset_of_subset a (F.lowerPatch_subset_image i)) hcover

/-- The actual attachment face of the closed `BC` cap lies on the outer
support frontier, with its endpoints retained in the shared shell. -/
theorem closure_output_inter_outerShell {a : ℝ} (ha : 0<a)
    (X₀ : Set (Ambient d)) (hX : IsClosed X₀) (hcover : thickening a F.image⊆X₀) :
    closure (F.configuration i a).output∩F.outerShell X₀ a=
      closure (F.configuration i a).output∩frontier (thickening a F.image) := by
  have hsub : (F.configuration i a).output⊆thickening a F.image := by
    rw [F.configuration_output_eq_thickening_sdiff i ha]
    exact sdiff_subset
  have hclX := closure_minimal (hsub.trans hcover) hX
  have hclO := closure_mono hsub
  rw [frontier,isOpen_thickening.interior_eq]
  ext x
  simp only [outerShell,mem_inter_iff,mem_sdiff]
  constructor
  · rintro ⟨hx,_,hn⟩
    exact ⟨hx,hclO hx,hn⟩
  · rintro ⟨hx,_,hn⟩
    exact ⟨hx,hclX hx,hn⟩

end SmoothDiskEmbedding

/-- In dimension one, the exact lower readout of the unit interval has an
excluded outer endpoint and an included inner endpoint. -/
theorem unitInterval_lowerReadout {a : ℝ} (ha : 0<a) :
    thickening a (closedBall (0:ℝ) 1)\thickening a ({1}:Set ℝ)=
      Ioc (-1-a) (1-a) := by
  rw [thickening_closedBall ha (by norm_num),thickening_singleton,Real.ball_eq_Ioo,
    Real.ball_eq_Ioo]
  ext x
  simp only [mem_sdiff,mem_Ioo,mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hu⟩,hn⟩
    refine ⟨by linarith,?_⟩
    by_contra h
    exact hn ⟨lt_of_not_ge h,by linarith⟩
  · rintro ⟨hl,hu⟩
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro ⟨h,_⟩
    linarith

/-- The upper readout has the opposite endpoint convention. -/
theorem unitInterval_upperReadout {a : ℝ} (ha : 0<a) :
    thickening a (closedBall (0:ℝ) 1)\thickening a ({-1}:Set ℝ)=
      Ico (-1+a) (1+a) := by
  rw [thickening_closedBall ha (by norm_num),thickening_singleton,Real.ball_eq_Ioo,
    Real.ball_eq_Ioo]
  ext x
  simp only [mem_sdiff,mem_Ioo,mem_Ico]
  constructor
  · rintro ⟨⟨hl,hu⟩,hn⟩
    refine ⟨?_,by linarith⟩
    by_contra h
    exact hn ⟨by linarith,lt_of_not_ge h⟩
  · rintro ⟨hl,hu⟩
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro ⟨_,h⟩
    linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.open_sdiff_eq_closure_sdiff_frontier,
      ``ExtendibilityPaper.Geometry.closed_sdiff_eq_outer_union_closure,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_output_eq_thickening_sdiff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_CD_eq_thickening_sdiff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_output_eq_closure_sdiff_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_CD_eq_closure_sdiff_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_closure_configuration_output,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_closure_configuration_CD,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_eq_outerShell_union_closure_output,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerComplement_eq_outerShell_union_closure_CD,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closure_output_inter_outerShell,
      ``ExtendibilityPaper.Geometry.unitInterval_lowerReadout,
      ``ExtendibilityPaper.Geometry.unitInterval_upperReadout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
