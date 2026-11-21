import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletionEmbedding
import ExtendibilityPaper.Geometry.WorkingCollarReverseDeep

/-!
# Constructed nearby lifts carry deep cores into the reference deep core

The complete nearby source embedding is constructed from the actual tame
parameter topology. Shrinking its open parameter neighborhood gives the
reverse deep-core containment while preserving joint continuity, physical
coordinates, the exact base inclusion, and the outer collar margin.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- An actual family of completed source embeddings carries the nearby
five-radius deep core into the reference three-radius deep core. No lift,
core comparison, or parameter neighborhood is assumed as input. -/
theorem exists_open_completed_embedded_reverse_deep (p : Point b R)
    (r : ℝ) (hr : 0 < r) (hR : 8*r < R) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (E : U × Completion b (4*r) → Completion b (8*r)),
      Continuous E ∧
      (∀ q : U, IsClosedEmbedding (fun x => E (q,x))) ∧
      (∀ q : U, ∀ x, p.completedMap (8*r) (E (q,x)) = q.val.completedMap (4*r) x) ∧
      (∀ x, E (⟨p,hp⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x) ∧
      (∀ q : U, ∀ x, -(6*r) < (E (q,x)).val.2) ∧
      (∀ q : U, (fun x => E (q,x)) '' (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
        original b (8*r) '' deepOriginal p.collar (3*r)) := by
  obtain ⟨W,hW,hpW,E,hE,hemb,hphysical,hbase,hmargin⟩ :=
    p.exists_open_completed_embedded_lift (8*r) (4*r) (by positivity) (by linarith)
      hR (6*r) (by linarith)
  obtain ⟨V,hV,hpV,hVW,hreverse⟩ := p.exists_open_reverse_deep r hr hR W hW hpW E hE
    hphysical hbase (fun q => (hemb q).injective)
  let j : V → W := fun q => ⟨q.val,hVW q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let F : V × Completion b (4*r) → Completion b (8*r) := fun qx => E (j qx.1,qx.2)
  refine ⟨V,hV,hpV,F,hE.comp ((hj.comp continuous_fst).prodMk continuous_snd),?_,?_,?_,?_,?_⟩
  · exact fun q => hemb (j q)
  · exact fun q x => hphysical (j q) x
  · exact hbase
  · exact fun q x => hmargin (j q) x
  · exact hreverse

/-- Pointwise form retaining the actual source coordinate of every point
in the nearby deep core. -/
theorem exists_open_reverse_deep_lift (p : Point b R)
    (r : ℝ) (hr : 0 < r) (hR : 8*r < R) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (E : U × Completion b (4*r) → Completion b (8*r)),
      Continuous E ∧
      (∀ q : U, Function.Injective (fun x => E (q,x))) ∧
      (∀ q : U, ∀ x, p.completedMap (8*r) (E (q,x)) = q.val.completedMap (4*r) x) ∧
      (∀ x, E (⟨p,hp⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x) ∧
      (∀ q : U, ∀ x ∈ deepOriginal q.val.collar (5*r),
        E (q,original b (4*r) x) ∈ original b (8*r) '' deepOriginal p.collar (3*r)) := by
  obtain ⟨U,hU,hp,E,hE,hemb,hphysical,hbase,_,hdeep⟩ :=
    p.exists_open_completed_embedded_reverse_deep r hr hR
  exact ⟨U,hU,hp,E,hE,fun q => (hemb q).injective,hphysical,hbase,
    fun q x hx => hdeep q ⟨original b (4*r) x,⟨x,hx,rfl⟩,rfl⟩⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_embedded_reverse_deep,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_reverse_deep_lift] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
