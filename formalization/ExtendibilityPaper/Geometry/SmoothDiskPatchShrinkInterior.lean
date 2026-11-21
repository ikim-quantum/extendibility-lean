import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkBoundary
import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkIsotopy
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import Mathlib.Topology.Connected.Clopen

/-! # The patch shrink preserves the original disk and its interior

The actual isotopy starts at the identity and preserves the actual frontier
at every time. A continuous trajectory outside that frontier cannot change
membership in the disk. This argument includes ambient dimension one and
does not assume a classification of complementary components.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.BoundaryPreservingMotion

/-- A connected continuous trajectory avoiding a frontier stays on the same
side, expressed directly as membership in the original set. -/
theorem mem_iff_of_avoids_frontier
    {T X : Type*} [TopologicalSpace T] [PreconnectedSpace T] [TopologicalSpace X]
    {f : T→X} (hf : Continuous f) (S : Set X)
    (havoid : ∀t, f t∉frontier S) (t u : T) : f t∈S ↔ f u∈S := by
  have hfront : frontier (f ⁻¹' S)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact havoid v (hf.frontier_preimage_subset S hv)
  have hclopen : IsClopen (f ⁻¹' S) := isClopen_iff_frontier_eq_empty.mpr hfront
  change t∈f ⁻¹' S ↔ u∈f ⁻¹' S
  rcases isClopen_iff.mp hclopen with h|h <;> simp only [h,mem_empty_iff_false,mem_univ]

/-- A continuous family starting at identity and preserving frontier membership
preserves every closed set whose frontier it preserves. -/
theorem mem_closed_iff_of_continuous_family
    {T X : Type*} [TopologicalSpace T] [PreconnectedSpace T] [TopologicalSpace X]
    (S : Set X) (hS : IsClosed S) (H : T→X→X)
    (hH : ∀x, Continuous (fun t => H t x))
    (t₀ : T) (hzero : ∀x, H t₀ x=x)
    (hfront : ∀t x, H t x∈frontier S ↔ x∈frontier S)
    (t : T) (x : X) : H t x∈S ↔ x∈S := by
  by_cases hx : x∈frontier S
  · exact iff_of_true (hS.frontier_subset ((hfront t x).mpr hx)) (hS.frontier_subset hx)
  · have havoid : ∀u, H u x∉frontier S := fun u hu => hx ((hfront u x).mp hu)
    simpa only [hzero] using mem_iff_of_avoids_frontier (hH x) S havoid t t₀

end ExtendibilityPaper.Geometry.BoundaryPreservingMotion

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall CompactFiberShrinkIsotopy
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R k : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hk : 0<k) (hk1 : k≤1)

theorem patchShrinkIsotopy_mem_boundary_iff (u : ℝ) (z : Ambient d) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u z ∈ range F.boundaryMap ↔
      z∈range F.boundaryMap :=
  F.patchShrink_mem_boundary_iff normal n hn hR hTube hc
    (factor_pos hk hk1 u) (factor_le_one hk1 u) z

/-- Every actual time slice preserves membership in the original closed disk. -/
theorem patchShrinkIsotopy_mem_image_iff (u : ℝ) (z : Ambient d) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u z ∈ F.image ↔ z∈F.image := by
  apply BoundaryPreservingMotion.mem_closed_iff_of_continuous_family F.image
    F.isCompact_image.isClosed
    (fun t x => F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 t x)
    _ 0 (F.patchShrinkIsotopy_zero normal n hn hR hc hTube hk hk1) _ u z
  · intro x
    exact Continuous.comp
      (g:=fun p : ℝ×Ambient d => F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 p.1 p.2)
      (f:=fun t : ℝ => (t,x))
      (F.contDiff_patchShrinkIsotopy normal n hn hR hc hTube hk hk1).continuous
      (continuous_id.prodMk continuous_const)
  · intro t x
    rw [← F.boundaryMap_range_eq_frontier]
    exact F.patchShrinkIsotopy_mem_boundary_iff normal n hn hR hc hTube hk hk1 t x

theorem patchShrinkIsotopy_image_image (u : ℝ) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u '' F.image = F.image := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.patchShrinkIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 u x).mpr hx
  · intro hz
    let H := F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    exact (F.patchShrinkIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 u
      (H.symm z)).mp (by
        change H (H.symm z)∈F.image
        simpa only [H.apply_symm_apply] using hz)

theorem patchShrinkIsotopy_image_interior (u : ℝ) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u '' interior F.image =
      interior F.image := by
  have h := (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u).toHomeomorph.image_interior F.image
  change F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u '' interior F.image =
    interior (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u '' F.image) at h
  rw [F.patchShrinkIsotopy_image_image normal n hn hR hc hTube hk hk1 u] at h
  exact h

theorem patchShrink_mem_image_iff (z : Ambient d) :
    F.patchShrink normal n hn hR hc hTube hk hk1 z ∈ F.image ↔ z∈F.image := by
  simpa only [F.patchShrinkIsotopy_one normal n hn hR hc hTube hk hk1] using
    F.patchShrinkIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 1 z

/-- The full physical disk is preserved, not merely its boundary. -/
theorem patchShrink_image_image :
    F.patchShrink normal n hn hR hc hTube hk hk1 '' F.image = F.image := by
  have he : (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 1 : Ambient d→Ambient d) =
      F.patchShrink normal n hn hR hc hTube hk hk1 :=
    funext (F.patchShrinkIsotopy_one normal n hn hR hc hTube hk hk1)
  simpa only [he] using F.patchShrinkIsotopy_image_image normal n hn hR hc hTube hk hk1 1

/-- The same actual ambient diffeomorphism preserves the disk interior. -/
theorem patchShrink_image_interior :
    F.patchShrink normal n hn hR hc hTube hk hk1 '' interior F.image = interior F.image := by
  have he : (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 1 : Ambient d→Ambient d) =
      F.patchShrink normal n hn hR hc hTube hk hk1 :=
    funext (F.patchShrinkIsotopy_one normal n hn hR hc hTube hk hk1)
  simpa only [he] using F.patchShrinkIsotopy_image_interior normal n hn hR hc hTube hk hk1 1

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.BoundaryPreservingMotion.mem_iff_of_avoids_frontier,
      ``ExtendibilityPaper.Geometry.BoundaryPreservingMotion.mem_closed_iff_of_continuous_family,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_mem_image_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_image_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_image_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_mem_image_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_image_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_image_interior] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
