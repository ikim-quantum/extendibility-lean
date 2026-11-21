import ExtendibilityPaper.Quantum.TameNearbyComparisonGeometry
import ExtendibilityPaper.Geometry.WorkingCollarNearbyDeepCover

/-! One family of actual nearby source embeddings simultaneously compares
entire exterior witnesses and genuine inward cores. Inward depth and outer
completion width are kept separate throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyCoreGeometry
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
open TameNearbySourceEmbedding TameMacroRecovery
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The same actual physical lift has a full exterior witness margin,
coverage of the reference width-three completion, and a deep interior
comparison. The neighborhood is chosen before all quantum input. -/
theorem exists_open_core_embeddings (H : AmbientSpinSystem.{0,u} (Ambient d))
    (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (E : ∀ q : O, ImmersedConstraints.SourceEmbedding
        (workingSource H q.val (4*r) (by linarith) (by linarith))
        (workingSource H p (8*r) (by linarith) hwidth)),
      Continuous (fun qx : O × Completion b (4*r) => (E qx.1).map qx.2) ∧
      (∀ q, IsClosedEmbedding (E q).map) ∧
      (∀ x, (E ⟨p,hp⟩).map x = inclusion (by linarith : 4*r ≤ 8*r) x) ∧
      (∀ q x, |((E q).map x).val.2-x.val.2| < r/2) ∧
      (∀ q, range (inclusion (b := b) (by linarith : 3*r ≤ 8*r)) ⊆ range (E q).map) ∧
      (∀ q, (E q).map '' witnessRegion b (4*r) (2*r) ⊆ cut p (8*r) (3*r)) ∧
      (∀ q, (E q).map '' visibleRegion b (4*r) ⊆ cut p (8*r) r) ∧
      (∀ q, original b (8*r) '' deepOriginal p.collar (5*r) ⊆
        (E q).map '' (original b (4*r) '' deepOriginal q.val.collar (3*r))) := by
  let L := p.nearbyCompletionLift (8*r) (4*r) (by linarith) (by linarith)
    hwidth (9*r) (by linarith)
  obtain ⟨U,hU,hpU,hUe⟩ := p.exists_open_completed_lift_embedding_cover
    (8*r) (4*r) (3*r) (by linarith) (by linarith) (by linarith) hwidth L
  obtain ⟨V,hV,hpV,hVh⟩ := p.exists_open_completed_lift_height
    (8*r) (4*r) (by linarith) (by linarith) L (by linarith : 0 < r/2)
  obtain ⟨D,hD,hpD,hDd⟩ := p.exists_open_completed_lift_deep_cover
    (8*r) (4*r) (3*r) (5*r) (by linarith) (by linarith) hwidth
    (by linarith) (by linarith) (by linarith) L
  let O := (U ∩ V) ∩ D
  have hp : p ∈ O := ⟨⟨hpU,hpV⟩,hpD⟩
  have hm (q : O) : q.val.completedContinuous (4*r) ∈ L.maps :=
    (hUe q.val q.property.1.1).choose
  let φ : O → L.maps := fun q => ⟨q.val.completedContinuous (4*r),hm q⟩
  have hφ : Continuous φ :=
    ((Point.continuous_completedContinuous (by linarith : 0 ≤ 4*r)).comp
      continuous_subtype_val).subtype_mk _
  let E (q : O) : ImmersedConstraints.SourceEmbedding
      (workingSource H q.val (4*r) (by linarith) (by linarith))
      (workingSource H p (8*r) (by linarith) hwidth) :=
    ofCompletedLift (L.map (φ q)) (hUe q.val q.property.1.1).choose_spec.1
      (fun x => L.physical (φ q,x))
  have hheight (q : O) (x : Completion b (4*r)) :
      |((E q).map x).val.2-x.val.2| < r/2 := by
    obtain ⟨hq,hh⟩ := hVh q.val q.property.1.2
    exact hh x
  have hwcut {t z : ℝ} (ht : 0 ≤ t) (hzt : z ≤ t) :
      witnessRegion b (8*r) z ⊆ cut p (8*r) t := by
    rcases p with ⟨f,h,n,hR,hc,hu⟩
    cases h
    intro x hx
    exact (mem_cutRegion_iff hu.some (8*r) (8*r) (by linarith) ht x).mpr
      ((neg_le_neg hzt).trans hx.le)
  refine ⟨O,(hU.inter hV).inter hD,hp,E,?_,?_,?_,hheight,?_,?_,?_,?_⟩
  · exact L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  · intro q
    exact (hUe q.val q.property.1.1).choose_spec.1
  · intro x
    exact L.base_lift x
  · intro q
    exact (hUe q.val q.property.1.1).choose_spec.2
  · intro q
    exact (image_witnessRegion_subset_of_height_close (E q).map (hheight q) (2*r)).trans
      (hwcut (by linarith) (by linarith))
  · intro q
    exact (image_visibleRegion_subset_of_height_close (E q).map (hheight q)).trans
      (hwcut hr.le (by linarith))
  · intro q
    obtain ⟨hq,hd⟩ := hDd q.val q.property.2
    exact hd

end ExtendibilityPaper.TameNearbyCoreGeometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyCoreGeometry.exists_open_core_embeddings] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
