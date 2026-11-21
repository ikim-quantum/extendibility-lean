import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition
import ExtendibilityPaper.Geometry.WorkingCollarCommonAnchorCore
import ExtendibilityPaper.Quantum.TameNearbySourceEmbedding
import ExtendibilityPaper.Quantum.TameMacroRecovery

/-! Actual common-anchor transitions as quantum source embeddings. Their
entire strict exterior witnesses lie in the host recovery cut; these facts
are obtained before selecting any state, reference data, or spectator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameAnchoredSourceEmbedding
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {P : Type*} [TopologicalSpace P]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (p : Point b R) (Q : P → Point b R)
variable (E : P → Completion b (4*r) → Completion b (8*r))
variable (hr : 0 < r) (hwidth : 8*r < R)
variable (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆
  range (E q))
variable (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)
variable (hinj : ∀ q, Function.Injective (E q))
variable (hphysical : ∀ q x,
  p.completedMap (8*r) (E q x) = (Q q).completedMap (4*r) x)

/-- The exact anchored source transition, retaining all source occurrences. -/
def sourceFour (q s : P) : ImmersedConstraints.SourceEmbedding
    (workingSource H (Q s) (3*r) (by linarith) (by linarith))
    (workingSource H (Q q) (4*r) (by linarith) (by linarith)) where
  map := anchoredTransition E hr hcover hheight q s
  injective := anchoredTransition_injective E hr hcover hheight hinj q s
  physical := anchoredTransition_physical E hr hcover hheight p Q hphysical q s

/-- The same source transition included into the width-eight quantum host. -/
def hostEight (q s : P) : ImmersedConstraints.SourceEmbedding
    (workingSource H (Q s) (3*r) (by linarith) (by linarith))
    (workingSource H (Q q) (8*r) (by linarith) hwidth) where
  map := inclusion (by linarith : 4*r ≤ 8*r) ∘
    (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q s).map
  injective := (WorkingCollar.inclusion_injective (by linarith : 4*r ≤ 8*r)).comp
    (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q s).injective
  physical := fun x => ((Q q).completedMap_inclusion _ _).trans
    ((sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q s).physical x)

variable (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2))

include hE in
theorem sourceFour_continuous_joint :
    Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical qsx.1.1 qsx.1.2).map qsx.2) :=
  continuous_anchoredTransition E hr hcover hheight hE hinj

include hE in
theorem hostEight_continuous_joint :
    Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      (hostEight H p Q E hr hwidth hcover hheight hinj hphysical qsx.1.1 qsx.1.2).map qsx.2) :=
  (WorkingCollar.continuous_inclusion (by linarith : 4*r ≤ 8*r)).comp
    (sourceFour_continuous_joint H p Q E hr hwidth hcover hheight hinj hphysical hE)

include hE in
theorem sourceFour_isClosedEmbedding (q s : P) :
    IsClosedEmbedding
      (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q s).map := by
  apply Continuous.isClosedEmbedding _
    (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q s).injective
  exact (sourceFour_continuous_joint H p Q E hr hwidth hcover hheight hinj hphysical hE).comp
    (show Continuous (fun x : Completion b (3*r) => ((q,s),x)) from
      continuous_const.prodMk continuous_id)

include hE in
theorem hostEight_isClosedEmbedding (q s : P) :
    IsClosedEmbedding
      (hostEight H p Q E hr hwidth hcover hheight hinj hphysical q s).map :=
  (inclusion_isClosedEmbedding (by linarith : 4*r ≤ 8*r)).comp
    (sourceFour_isClosedEmbedding H p Q E hr hwidth hcover hheight hinj hphysical hE q s)

theorem sourceFour_diagonal (q : P) (x : Completion b (3*r)) :
    (sourceFour H p Q E hr hwidth hcover hheight hinj hphysical q q).map x =
      inclusion (by linarith : 3*r ≤ 4*r) x :=
  anchoredTransition_diagonal E hr hcover hheight hinj q x

theorem hostEight_diagonal (q : P) (x : Completion b (3*r)) :
    (hostEight H p Q E hr hwidth hcover hheight hinj hphysical q q).map x =
      inclusion (by linarith : 3*r ≤ 8*r) x := by
  change WorkingCollar.inclusion (by linarith : 4*r ≤ 8*r)
    (anchoredTransition E hr hcover hheight q q x) = _
  rw [anchoredTransition_diagonal E hr hcover hheight hinj]
  rfl

theorem hostEight_height (q s : P) (x : Completion b (3*r)) :
    |((hostEight H p Q E hr hwidth hcover hheight hinj hphysical q s).map x).val.2 -
      x.val.2| < r/2 :=
  anchoredTransition_height E hr hcover hheight q s x

private theorem witness_subset_cut (q : Point b R) {a z t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hzt : z ≤ t) :
    witnessRegion b a z ⊆ TameMacroRecovery.cut q a t := by
  rcases q with ⟨f,h,n,hR,hc,hu⟩
  cases h
  intro x hx
  exact (mem_cutRegion_iff hu.some a a ha ht x).mpr
    ((neg_le_neg hzt).trans hx.le)

theorem hostEight_witness (q s : P) :
    (hostEight H p Q E hr hwidth hcover hheight hinj hphysical q s).map ''
      witnessRegion b (3*r) (2*r) ⊆ TameMacroRecovery.cut (Q q) (8*r) (3*r) :=
  (image_witnessRegion_subset_of_height_close _
    (hostEight_height H p Q E hr hwidth hcover hheight hinj hphysical q s) (2*r)).trans
    (witness_subset_cut (Q q) (by linarith) (by linarith) (by linarith))

theorem hostEight_visible (q s : P) :
    (hostEight H p Q E hr hwidth hcover hheight hinj hphysical q s).map ''
      visibleRegion b (3*r) ⊆ TameMacroRecovery.cut (Q q) (8*r) r :=
  (image_visibleRegion_subset_of_height_close _
    (hostEight_height H p Q E hr hwidth hcover hheight hinj hphysical q s)).trans
    (witness_subset_cut (Q q) (by linarith) hr.le (by linarith))

/-- Actual pairwise quantum source embeddings on one open tame parameter
neighborhood. No lift family is assumed, and the construction is independent
of quantum reference data and the spectator system. -/
theorem exists_open_host_embeddings (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (_hp : p ∈ O)
      (T : ∀ q s : O, ImmersedConstraints.SourceEmbedding
        (workingSource H s.val (3*r) (by linarith) (by linarith))
        (workingSource H q.val (8*r) (by linarith) hwidth)),
      Continuous (fun qsx : (O × O) × Completion b (3*r) =>
        (T qsx.1.1 qsx.1.2).map qsx.2) ∧
      (∀ q s, IsClosedEmbedding (T q s).map) ∧
      (∀ q x, (T q q).map x = inclusion (by linarith : 3*r ≤ 8*r) x) ∧
      (∀ q s x, |((T q s).map x).val.2-x.val.2| < r/2) ∧
      (∀ q s, (T q s).map '' witnessRegion b (3*r) (2*r) ⊆
        TameMacroRecovery.cut q.val (8*r) (3*r)) ∧
      (∀ q s, (T q s).map '' visibleRegion b (3*r) ⊆
        TameMacroRecovery.cut q.val (8*r) r) := by
  obtain ⟨O,hO,hp,E,hE,hemb,hphysical,_,hcover,hheight,_,_⟩ :=
    p.exists_open_common_anchor_core r hr hwidth
  let E' : O → Completion b (4*r) → Completion b (8*r) := fun q x => E (q,x)
  have hinj : ∀ q, Function.Injective (E' q) := fun q => (hemb q).injective
  let T := hostEight H p (fun q : O => q.val) E' hr hwidth hcover hheight hinj hphysical
  exact ⟨O,hO,hp,T,
    hostEight_continuous_joint H p _ E' hr hwidth hcover hheight hinj hphysical hE,
    hostEight_isClosedEmbedding H p _ E' hr hwidth hcover hheight hinj hphysical hE,
    hostEight_diagonal H p _ E' hr hwidth hcover hheight hinj hphysical,
    hostEight_height H p _ E' hr hwidth hcover hheight hinj hphysical,
    hostEight_witness H p _ E' hr hwidth hcover hheight hinj hphysical,
    hostEight_visible H p _ E' hr hwidth hcover hheight hinj hphysical⟩

end ExtendibilityPaper.TameAnchoredSourceEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.sourceFour,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.hostEight,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.sourceFour_isClosedEmbedding,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.hostEight_isClosedEmbedding,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.hostEight_witness,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.hostEight_visible,
      ``ExtendibilityPaper.TameAnchoredSourceEmbedding.exists_open_host_embeddings] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
