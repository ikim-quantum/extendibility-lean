import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Maps.Proper.Basic
import Lean.Util.CollectAxioms

/-!
# Interior and boundary of a smoothly embedded compact convex set

An actual inverse on the compact image is obtained from injectivity. At an
ambient interior image point its derivative is the inverse of the source
derivative, even when the source derivative is only given within the closed
set. The convex-interior theorem then prevents a source boundary point from
mapping to ambient interior. The forward direction uses the inverse function
theorem only at source interior points.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.EmbeddedBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Set E} {f : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The actual inverse of a continuous injection on a compact source is
continuous on its image; no inverse continuity is assumed. -/
theorem continuousOn_invFunOn (hS : IsCompact S) (hf : ContinuousOn f S)
    (hinj : InjOn f S) : ContinuousOn (invFunOn f S) (f '' S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let g : (f '' S) → S := fun y => ⟨invFunOn f S y.val,invFunOn_mem y.property⟩
  have hg : Continuous g := by
    apply continuous_of_isClosed_graph
    have he : g.graph = {z : (f '' S) × S | f z.2.val = z.1.val} := by
      ext z
      change g z.1 = z.2 ↔ f z.2.val = z.1.val
      constructor
      · intro hz
        have hh := congrArg (fun a : S => f a.val) hz
        exact hh.symm.trans (invFunOn_eq z.1.property)
      · intro hz
        apply Subtype.ext
        apply hinj (g z.1).property z.2.property
        exact (invFunOn_eq z.1.property).trans hz.symm
    rw [he]
    exact isClosed_eq (hf.domRestrict.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

/-- A boundary preimage cannot map into the ambient interior of the image.
Only the actual within-source derivative is needed at the source point. -/
theorem mem_interior_of_image_mem_interior (hS : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) (hf : ContinuousOn f S) (hinj : InjOn f S)
    {x : E} (hx : x ∈ S) (f' : E ≃L[ℝ] F)
    (hDf : HasFDerivWithinAt f (f' : E →L[ℝ] F) S x)
    (himage : f x ∈ interior (f '' S)) : x ∈ interior S := by
  let g := invFunOn f S
  have hleft : g (f x) = x := hinj.leftInvOn_invFunOn hx
  have hmaps : MapsTo g (f '' S) S := fun y hy => invFunOn_mem hy
  have hcont := continuousOn_invFunOn hS hf hinj
  have hT : Tendsto g (𝓝[f '' S] f x) (𝓝[S] g (f x)) :=
    (hcont (f x) ⟨x,hx,rfl⟩).tendsto_nhdsWithin hmaps
  have hDf' : HasFDerivWithinAt f (f' : E →L[ℝ] F) S (g (f x)) := by
    rwa [hleft]
  have hDg : HasFDerivWithinAt g (f'.symm : F →L[ℝ] E) (f '' S) (f x) :=
    hDf'.of_local_left_inverse hT ⟨x,hx,rfl⟩ (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact invFunOn_eq hy)
  have hn : f '' S ∈ 𝓝 (f x) := mem_interior_iff_mem_nhds.mp himage
  have hDa := hDg.hasFDerivAt hn
  have hgint := hDa.differentiableAt.mem_interior_convex_of_surjective_fderiv
    hn hconv hS.isClosed hint hmaps (by rw [hDa.fderiv]; exact f'.symm.surjective)
  rwa [hleft] at hgint

/-- A single nondegenerate boundary point maps to the actual image frontier.
This direction needs no ambient smooth extension and no completeness. -/
theorem image_mem_frontier_of_mem_frontier (hS : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) (hf : ContinuousOn f S) (hinj : InjOn f S)
    {x : E} (hx : x ∈ frontier S) (f' : E ≃L[ℝ] F)
    (hDf : HasFDerivWithinAt f (f' : E →L[ℝ] F) S x) :
    f x ∈ frontier (f '' S) := by
  have hxS : x ∈ S := hS.isClosed.closure_subset (frontier_subset_closure hx)
  rw [(hS.image_of_continuousOn hf).isClosed.frontier_eq]
  refine ⟨⟨x,hxS,rfl⟩,?_⟩
  intro h
  exact hx.2 (mem_interior_of_image_mem_interior hS hconv hint hf hinj hxS f' hDf h)

variable [CompleteSpace E]

/-- At interior points a C¹ map with invertible derivative maps a source
neighborhood to a genuine ambient neighborhood. -/
theorem image_mem_interior_of_mem_interior (hf : ContDiffOn ℝ 1 f S)
    {x : E} (hx : x ∈ interior S) (f' : E ≃L[ℝ] F)
    (hDf : HasFDerivWithinAt f (f' : E →L[ℝ] F) S x) :
    f x ∈ interior (f '' S) := by
  have hn : S ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hstrict := (hf.contDiffAt hn).hasStrictFDerivAt' (hDf.hasFDerivAt hn)
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← hstrict.map_nhds_eq_of_equiv]
  exact image_mem_map hn

/-- Exact interior-image equality for an actual compact convex embedding.
All inverse and openness properties are derived from the stated analytic data. -/
theorem image_interior_eq (hS : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) (hf : ContDiffOn ℝ 1 f S) (hinj : InjOn f S)
    (hDf : ∀ x ∈ S, ∃ f' : E ≃L[ℝ] F, HasFDerivWithinAt f (f' : E →L[ℝ] F) S x) :
    f '' interior S = interior (f '' S) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨f',hD⟩ := hDf x (interior_subset hx)
    exact image_mem_interior_of_mem_interior hf hx f' hD
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    obtain ⟨f',hD⟩ := hDf x hx
    exact ⟨x,mem_interior_of_image_mem_interior hS hconv hint hf.continuousOn hinj hx f' hD hy,rfl⟩

/-- The source frontier maps exactly to the ambient frontier of the image.
This proves the boundary-image identity rather than assuming it. -/
theorem image_frontier_eq (hS : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) (hf : ContDiffOn ℝ 1 f S) (hinj : InjOn f S)
    (hDf : ∀ x ∈ S, ∃ f' : E ≃L[ℝ] F, HasFDerivWithinAt f (f' : E →L[ℝ] F) S x) :
    f '' frontier S = frontier (f '' S) := by
  rw [hS.isClosed.frontier_eq,(hS.image_of_continuousOn hf.continuousOn).isClosed.frontier_eq,
    ← image_interior_eq hS hconv hint hf hinj hDf]
  exact hinj.image_sdiff_subset interior_subset

end ExtendibilityPaper.Geometry.EmbeddedBoundary

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.continuousOn_invFunOn,
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.mem_interior_of_image_mem_interior,
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.image_mem_frontier_of_mem_frontier,
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.image_mem_interior_of_mem_interior,
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.image_interior_eq,
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.image_frontier_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
