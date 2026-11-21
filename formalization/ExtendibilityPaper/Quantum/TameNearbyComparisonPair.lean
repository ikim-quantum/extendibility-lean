import ExtendibilityPaper.Quantum.TameNearbyCoreGeometry
import ExtendibilityPaper.Quantum.TameNearbyInverseEmbedding
import ExtendibilityPaper.Quantum.TameStateFamilyWidth
import ExtendibilityPaper.Geometry.WorkingCollarReverseDeep

/-! Forward and reverse nearby source comparisons from the same physical lift.
All full witness margins and the fixed deep core inclusion are established
geometrically, before local data, quantum states, or spectator choices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyComparisonPair
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
open TameNearbySourceEmbedding TameMacroRecovery
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The reverse map factors through the width-four source, where it is the
literal inverse of the chosen forward map on the covered width-three source. -/
structure Pair (p q : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) where
  forward : ImmersedConstraints.SourceEmbedding
    (workingSource H q (4*r) (by linarith) (by linarith))
    (workingSource H p (8*r) (by linarith) hwidth)
  inverseFour : ImmersedConstraints.SourceEmbedding
    (workingSource H p (3*r) (by linarith) (by linarith))
    (workingSource H q (4*r) (by linarith) (by linarith))
  backward : ImmersedConstraints.SourceEmbedding
    (workingSource H p (3*r) (by linarith) (by linarith))
    (workingSource H q (8*r) (by linarith) hwidth)
  forward_closed : IsClosedEmbedding forward.map
  inverseFour_closed : IsClosedEmbedding inverseFour.map
  backward_closed : IsClosedEmbedding backward.map
  forward_inverse : ∀ z, forward.map (inverseFour.map z) = inclusion (by linarith : 3*r≤8*r) z
  backward_factor : ∀ z, backward.map z = inclusion (by linarith : 4*r≤8*r) (inverseFour.map z)
  forward_witness : forward.map '' witnessRegion b (4*r) (2*r) ⊆ cut p (8*r) (3*r)
  forward_visible : forward.map '' visibleRegion b (4*r) ⊆ cut p (8*r) r
  backward_witness : backward.map '' witnessRegion b (3*r) (2*r) ⊆ cut q (8*r) (3*r)
  backward_visible : backward.map '' visibleRegion b (3*r) ⊆ cut q (8*r) r
  deep_cover : original b (8*r) '' deepOriginal p.collar (5*r) ⊆
    forward.map '' (original b (4*r) '' deepOriginal q.collar (3*r))

/-- Construct the simultaneous pair on an actual open neighborhood. Joint
continuity of the reverse map follows from compactness of the forward source. -/
theorem exists_open_pairs (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (P : ∀ q : O, Pair H p q.val hr hwidth),
      Continuous (fun qx : O × Completion b (4*r) => (P qx.1).forward.map qx.2) ∧
      Continuous (fun qx : O × Completion b (3*r) => (P qx.1).inverseFour.map qx.2) ∧
      Continuous (fun qx : O × Completion b (3*r) => (P qx.1).backward.map qx.2) ∧
      (∀ x, (P ⟨p,hp⟩).forward.map x = inclusion (by linarith : 4*r≤8*r) x) := by
  obtain ⟨O,hO,hp,E,hcont,hemb,hbase,hheight,hcover,hW,hV,hdeep⟩ :=
    TameNearbyCoreGeometry.exists_open_core_embeddings H p hr hwidth
  let J (q : O) : ImmersedConstraints.SourceEmbedding
      (workingSource H p (3*r) (by linarith) (by linarith))
      (workingSource H q.val (4*r) (by linarith) (by linarith)) :=
    inverseSourceEmbedding (E q).map (hemb q) (by linarith) (hcover q) (E q).physical
  have hJclosed (q : O) : IsClosedEmbedding (J q).map :=
    inverseSourceEmbedding_isClosedEmbedding (E q).map (hemb q) (by linarith)
      (hcover q) (E q).physical
  let J8 (q : O) : ImmersedConstraints.SourceEmbedding
      (workingSource H p (3*r) (by linarith) (by linarith))
      (workingSource H q.val (8*r) (by linarith) hwidth) := {
    map := inclusion (by linarith : 4*r≤8*r) ∘ (J q).map
    injective := (WorkingCollar.inclusion_injective (by linarith : 4*r≤8*r)).comp (J q).injective
    physical := fun x => (q.val.completedMap_inclusion _ _).trans ((J q).physical x) }
  have hJheight (q : O) (x : Completion b (3*r)) :
      |((J8 q).map x).val.2-x.val.2| < r/2 :=
    inverseLift_height_close (E q).map (by linarith) (hcover q) (hheight q) x
  have hwcut (q : Point b R) {t z : ℝ} (ht : 0 ≤ t) (hzt : z ≤ t) :
      witnessRegion b (8*r) z ⊆ cut q (8*r) t := by
    rcases q with ⟨f,h,n,hR,hc,hu⟩
    cases h
    intro x hx
    exact (mem_cutRegion_iff hu.some (8*r) (8*r) (by linarith) ht x).mpr
      ((neg_le_neg hzt).trans hx.le)
  let P (q : O) : Pair H p q.val hr hwidth := {
    forward := E q
    inverseFour := J q
    backward := J8 q
    forward_closed := hemb q
    inverseFour_closed := hJclosed q
    backward_closed := (inclusion_isClosedEmbedding (by linarith : 4*r≤8*r)).comp (hJclosed q)
    forward_inverse := inverseSourceEmbedding_right (E q).map (hemb q) (by linarith)
      (hcover q) (E q).physical
    backward_factor := fun _ => rfl
    forward_witness := hW q
    forward_visible := hV q
    backward_witness := (image_witnessRegion_subset_of_height_close (J8 q).map
      (hJheight q) (2*r)).trans (hwcut q.val (by linarith) (by linarith))
    backward_visible := (image_visibleRegion_subset_of_height_close (J8 q).map
      (hJheight q)).trans (hwcut q.val hr.le (by linarith))
    deep_cover := hdeep q }
  have hJcont : Continuous (fun qx : O × Completion b (3*r) => (J qx.1).map qx.2) :=
    continuous_inverseLift_joint (fun q => (E q).map) (by linarith)
      hcover hcont (fun q => (hemb q).injective)
  refine ⟨O,hO,hp,P,hcont,hJcont,?_,hbase⟩
  exact (WorkingCollar.continuous_inclusion (by linarith : 4*r≤8*r)).comp hJcont

/-- Shrinking the same pair's neighborhood adds the reverse deep-core
inclusion without changing either source map or either inverse identity. -/
theorem exists_open_pairs_with_reverse_deep (p : Point b R) {r : ℝ}
    (hr : 0<r) (hwidth : 8*r<R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p∈O)
      (P : ∀ q : O, Pair H p q.val hr hwidth),
      Continuous (fun qx : O × Completion b (4*r) => (P qx.1).forward.map qx.2) ∧
      Continuous (fun qx : O × Completion b (3*r) => (P qx.1).inverseFour.map qx.2) ∧
      Continuous (fun qx : O × Completion b (3*r) => (P qx.1).backward.map qx.2) ∧
      (∀ x, (P ⟨p,hp⟩).forward.map x = inclusion (by linarith : 4*r≤8*r) x) ∧
      (∀ q : O, (P q).forward.map '' (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
        original b (8*r) '' deepOriginal p.collar (3*r)) := by
  obtain ⟨W,hW,hpW,P,hF,hJ,hG,hbase⟩ := exists_open_pairs H p hr hwidth
  obtain ⟨O,hO,hp,hOW,hdeep⟩ := p.exists_open_reverse_deep r hr hwidth W hW hpW
    (fun qx => (P qx.1).forward.map qx.2) hF
    (fun q x => (P q).forward.physical x) hbase (fun q => (P q).forward.injective)
  let j : O → W := fun q => ⟨q.val,hOW q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact ⟨O,hO,hp,fun q => P (j q),
    hF.comp ((hj.comp continuous_fst).prodMk continuous_snd),
    hJ.comp ((hj.comp continuous_fst).prodMk continuous_snd),
    hG.comp ((hj.comp continuous_fst).prodMk continuous_snd),hbase,hdeep⟩

end ExtendibilityPaper.TameNearbyComparisonPair

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyComparisonPair.exists_open_pairs,
      ``ExtendibilityPaper.TameNearbyComparisonPair.exists_open_pairs_with_reverse_deep] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Nearby comparison pairs depend on forbidden axiom {ax}"
