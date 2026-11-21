import ExtendibilityPaper.Geometry.TameRelativeBuffer
import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.MainScaleConstants

/-! A later working scale only restricts the existing completion. The path,
source occurrences, fixed collar, endpoint, and data domain are unchanged. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {Q a c w v : ℝ}

/-- Literal collar inclusion preserves global injectivity on a smaller width. -/
theorem completedMap_injective_of_le (p : Point b Q) (hac : a≤c)
    (h : Function.Injective (p.completedMap c)) :
    Function.Injective (p.completedMap a) := by
  intro x y hxy
  apply WorkingCollar.inclusion_injective hac
  apply h
  simpa only [p.completedMap_inclusion] using hxy

/-- Both the bookkeeping width and the strict selected cutoff may decrease. -/
theorem selectedWitness_image_subset_of_le (p : Point b Q) (K : Set N)
    (hac : a≤c) (hwa : w≤a) (hwv : w≤v) {X : Set (Ambient d)}
    (hX : p.completedMap c '' WorkingCollar.selectedWitnessRegion b c K v⊆X) :
    p.completedMap a '' WorkingCollar.selectedWitnessRegion b a K w⊆X := by
  rintro _ ⟨z,hz,rfl⟩
  apply hX
  refine ⟨WorkingCollar.inclusion hac z,?_,p.completedMap_inclusion hac z⟩
  apply WorkingCollar.selectedWitnessRegion_mono_width b c K hwv
  rw [←WorkingCollar.inclusion_image_selectedWitnessRegion b hac hwa K]
  exact ⟨z,hz,rfl⟩

theorem completedMap_isClosedEmbedding_of_le [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (p : Point b Q) (hac : a≤c)
    (h : IsClosedEmbedding (p.completedMap c)) :
    IsClosedEmbedding (p.completedMap a) := by
  have he := h.comp (WorkingCollar.inclusion_isClosedEmbedding (b:=b) hac)
  convert he using 1
  funext z
  exact (p.completedMap_inclusion hac z).symm

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

namespace ExtendibilityPaper.Geometry.TameRelative.Reference
open TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {Q : ℝ} {K : Set N}
variable (F : Reference b Q K) {q : Region F}
variable (γ : Path (Region.basePoint F) q) {U : Set (Ambient d)}
variable (hbuffer : ∀t, (γ t).val.HasDataBuffer U (Q/(2:ℝ)))
variable {r : ℝ} (hr : 0<r) (hscale : r≤MainScales.macroscopic d*Q)

omit [NeZero d] in
include hr hscale in
theorem workingScale_width_le : 8*r≤Q/(2:ℝ) := by
  have hh := MainScales.reconstruction_bound hr hscale
  linarith

include hbuffer hr hscale in
theorem workingScale_source_buffer : F.base.HasDataBuffer U (8*r) := by
  have h := (hbuffer 0).restrict (workingScale_width_le hr hscale)
  change (γ 0).val.HasDataBuffer U (8*r) at h
  rw [γ.source] at h
  exact h

include hbuffer hr hscale in
theorem workingScale_target_buffer : q.val.HasDataBuffer U (8*r) := by
  have h := (hbuffer 1).restrict (workingScale_width_le hr hscale)
  simpa only [γ.target] using h

/-- The identical geometric path in the smaller buffered parameter space. -/
def workingScalePath :
    Path
      (⟨Region.basePoint F,workingScale_source_buffer F γ hbuffer hr hscale⟩ :
        BufferedRegion F (8*r) U)
      ⟨q,workingScale_target_buffer F γ hbuffer hr hscale⟩ where
  toFun t := ⟨γ t,(hbuffer t).restrict (workingScale_width_le hr hscale)⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

@[simp] theorem workingScalePath_val (t : unitInterval) :
    (workingScalePath F γ hbuffer hr hscale t).val=γ t := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
include hr hscale in
theorem workingScale_endpoint_injective
    (hemb : IsClosedEmbedding (q.val.completedMap (Q/(2:ℝ)))) :
    Function.Injective (q.val.completedMap (8*r)) :=
  q.val.completedMap_injective_of_le (workingScale_width_le hr hscale) hemb.injective

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
include hr hscale in
theorem workingScale_endpoint_selected_injective
    (hemb : IsClosedEmbedding (q.val.completedMap (Q/(2:ℝ)))) :
    InjOn (q.val.completedMap (8*r)) (selectedWitnessRegion b (8*r) K (2*r)) :=
  (workingScale_endpoint_injective F hr hscale hemb).injOn

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
include hr hscale in
theorem workingScale_endpoint_selected_image {X₀ : Set (Ambient d)}
    (hX : q.val.completedMap (Q/(2:ℝ)) ''
      selectedWitnessRegion b (Q/(2:ℝ)) K (Q/(2:ℝ))⊆X₀) :
    q.val.completedMap (8*r) '' selectedWitnessRegion b (8*r) K (2*r)⊆X₀ := by
  have hw := workingScale_width_le hr hscale
  exact q.val.selectedWitness_image_subset_of_le K hw (by linarith) (by linarith) hX

include hbuffer hr hscale in
/-- All endpoint properties are inherited by the same later buffered path. -/
theorem exists_workingScalePath {X₀ : Set (Ambient d)}
    (hemb : IsClosedEmbedding (q.val.completedMap (Q/(2:ℝ))))
    (hX : q.val.completedMap (Q/(2:ℝ)) ''
      selectedWitnessRegion b (Q/(2:ℝ)) K (Q/(2:ℝ))⊆X₀) :
    ∃ hbase : F.base.HasDataBuffer U (8*r),
      ∃ q' : BufferedRegion F (8*r) U,
      ∃ δ : Path (⟨Region.basePoint F,hbase⟩ : BufferedRegion F (8*r) U) q',
        q'.val=q ∧ (∀t, (δ t).val=γ t) ∧
        Function.Injective (q'.val.val.completedMap (8*r)) ∧
        InjOn (q'.val.val.completedMap (8*r)) (selectedWitnessRegion b (8*r) K (2*r)) ∧
        q'.val.val.completedMap (8*r) '' selectedWitnessRegion b (8*r) K (2*r)⊆X₀ := by
  exact ⟨workingScale_source_buffer F γ hbuffer hr hscale,_,
    workingScalePath F γ hbuffer hr hscale,rfl,fun _ => rfl,
    workingScale_endpoint_injective F hr hscale hemb,
    workingScale_endpoint_selected_injective F hr hscale hemb,
    workingScale_endpoint_selected_image F hr hscale hX⟩

end ExtendibilityPaper.Geometry.TameRelative.Reference

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_injective_of_le,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.selectedWitness_image_subset_of_le,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_isClosedEmbedding_of_le,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_width_le,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScalePath,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScalePath_val,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_injective,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_selected_injective,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_selected_image,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_workingScalePath] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
