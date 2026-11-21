import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Compact sets pulled back into an actual open chart

Restricting to the chart source removes extraneous global preimages. The
selected preimage is the literal inverse-chart image, hence compact when
the original compact set lies in the chart target.
-/
open Set
namespace ExtendibilityPaper.Geometry.SmoothChartSublevel
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
variable (e : OpenPartialHomeomorph E F) {K : Set F} (hKU : K⊆e.target)

include hKU in
theorem source_preimage_eq_inverse_image : e.source ∩ e ⁻¹' K=e.symm '' K := by
  ext x
  constructor
  · intro hx
    exact ⟨e x,hx.2,e.left_inv hx.1⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e.map_target (hKU hy),by simpa only [mem_preimage,e.right_inv (hKU hy)] using hy⟩

include hKU in
theorem isCompact_source_preimage (hK : IsCompact K) :
    IsCompact (e.source ∩ e ⁻¹' K) := by
  rw [source_preimage_eq_inverse_image e hKU]
  exact hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)

include hKU in
theorem image_source_preimage : e '' (e.source ∩ e ⁻¹' K)=K := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro hy
    exact ⟨e.symm y,⟨e.map_target (hKU hy),by
      simpa only [mem_preimage,e.right_inv (hKU hy)] using hy⟩,e.right_inv (hKU hy)⟩

end ExtendibilityPaper.Geometry.SmoothChartSublevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothChartSublevel.source_preimage_eq_inverse_image,
      ``ExtendibilityPaper.Geometry.SmoothChartSublevel.isCompact_source_preimage,
      ``ExtendibilityPaper.Geometry.SmoothChartSublevel.image_source_preimage] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
