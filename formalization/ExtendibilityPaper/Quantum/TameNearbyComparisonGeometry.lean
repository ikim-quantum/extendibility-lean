import ExtendibilityPaper.Quantum.TameNearbySourceEmbedding
import ExtendibilityPaper.Geometry.WorkingCollarNearbyHeight
import ExtendibilityPaper.Quantum.TameMacroRecovery

/-! Actual nearby source embeddings with simultaneous control of the full
exterior witness. These are the geometric inclusions used by the restriction
map in the manuscript's equation `restrict-ICS`. They concern entire source
regions, retaining distinct sheets even when physical images coincide. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbySourceEmbedding
open Geometry Geometry.TameParameterSpace TameStateFamily WorkingCollar
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- One open neighborhood and one family of physical source embeddings give
all witness comparisons at once. No quantum state, spectator, or choice of a
test patch enters the construction. -/
theorem exists_open_sourceEmbedding_witness_comparison
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (p : Point b R)
    (a c e : ℝ) (he : 0 ≤ e) (hec : e < c) (hca : c < a) (haR : a < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (E : ∀ q : O, ImmersedConstraints.SourceEmbedding
        (workingSource H q.val c (he.trans hec.le) (hca.trans haR))
        (workingSource H p a ((he.trans hec.le).trans hca.le) haR)),
      Continuous (fun qx : O × Completion b c => (E qx.1).map qx.2) ∧
      (∀ q, IsClosedEmbedding (E q).map) ∧
      (∀ x, (E ⟨p,hp⟩).map x = inclusion hca.le x) ∧
      (∀ q x, |((E q).map x).val.2-x.val.2| < ε) ∧
      (∀ q, (E q).map '' visibleRegion b c ⊆ witnessRegion b a ε) ∧
      (∀ q t, (E q).map '' witnessRegion b c t ⊆ witnessRegion b a (t+ε)) ∧
      (∀ q, visibleRegion b a ⊆ (E q).map '' witnessRegion b c ε) ∧
      (∀ q, witnessRegion b a e ⊆ (E q).map '' witnessRegion b c (e+ε)) ∧
      (∀ q, range (inclusion (b := b) (hec.le.trans hca.le)) ⊆ range (E q).map) := by
  let L := p.nearbyCompletionLift a c (he.trans hec.le) hca haR (a+1) (by linarith)
  obtain ⟨U,hU,hpU,hUe⟩ :=
    p.exists_open_completed_lift_embedding_cover a c e he hec hca.le haR L
  obtain ⟨V,hV,hpV,hVh⟩ :=
    p.exists_open_completed_lift_witness_comparison a c e he hec hca.le haR L hε
  let O := U ∩ V
  have hp : p ∈ O := ⟨hpU,hpV⟩
  have hm (q : O) : q.val.completedContinuous c ∈ L.maps :=
    (hUe q.val q.property.1).choose
  let φ : O → L.maps := fun q => ⟨q.val.completedContinuous c,hm q⟩
  have hφ : Continuous φ :=
    ((Point.continuous_completedContinuous (he.trans hec.le)).comp
      continuous_subtype_val).subtype_mk _
  let E (q : O) : ImmersedConstraints.SourceEmbedding
      (workingSource H q.val c (he.trans hec.le) (hca.trans haR))
      (workingSource H p a ((he.trans hec.le).trans hca.le) haR) :=
    ofCompletedLift (L.map (φ q)) (hUe q.val q.property.1).choose_spec.1
      (fun x => L.physical (φ q,x))
  refine ⟨O,hU.inter hV,hp,E,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  · intro q
    exact (hUe q.val q.property.1).choose_spec.1
  · intro x
    exact L.base_lift x
  · intro q x
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh.1 x
  · intro q
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh.2.1
  · intro q t
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh.2.2.1 t
  · intro q
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh.2.2.2.1
  · intro q
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh.2.2.2.2
  · intro q
    exact (hUe q.val q.property.1).choose_spec.2

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
private theorem witness_subset_cut (p : Point b R) {a t w : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hwt : w ≤ t) :
    witnessRegion b a w ⊆ TameMacroRecovery.cut p a t := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  intro z hz
  apply (WorkingCollar.mem_cutRegion_iff hu.some a a ha ht z).mpr
  exact (neg_le_neg hwt).trans hz.le

/-- The entire prescribed witness of each nearby region fits inside the
actual three-radius macro output. Working width four is sufficient for the
usual strict two-radius witness, and does not change its original IC. -/
theorem exists_open_macro_witness_embeddings
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (p : Point b R)
    {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (E : ∀ q : O, ImmersedConstraints.SourceEmbedding
        (workingSource H q.val (4*r) (by linarith) (by linarith))
        (workingSource H p (8*r) (by linarith) hwidth)),
      Continuous (fun qx : O × Completion b (4*r) => (E qx.1).map qx.2) ∧
      (∀ q, IsClosedEmbedding (E q).map) ∧
      (∀ x, (E ⟨p,hp⟩).map x = inclusion (by linarith : 4*r ≤ 8*r) x) ∧
      (∀ q, (E q).map '' witnessRegion b (4*r) (2*r) ⊆
        TameMacroRecovery.cut p (8*r) (3*r)) ∧
      (∀ q, (E q).map '' visibleRegion b (4*r) ⊆
        TameMacroRecovery.cut p (8*r) r) ∧
      (∀ q, visibleRegion b (8*r) ⊆ (E q).map '' witnessRegion b (4*r) (r/2)) ∧
      (∀ q, witnessRegion b (8*r) (2*r) ⊆
        (E q).map '' witnessRegion b (4*r) (2*r+r/2)) := by
  obtain ⟨O,hO,hp,E,hcont,hemb,hbase,_,hvis,hwit,hcover,hcoverw,_⟩ :=
    exists_open_sourceEmbedding_witness_comparison H p (8*r) (4*r) (2*r)
      (by linarith) (by linarith) (by linarith) hwidth (by linarith : 0 < r/2)
  refine ⟨O,hO,hp,E,hcont,hemb,hbase,?_,?_,hcover,hcoverw⟩
  · intro q
    exact (hwit q (2*r)).trans (witness_subset_cut p (by linarith)
      (by linarith) (by linarith))
  · intro q
    exact (hvis q).trans (witness_subset_cut p (by linarith)
      hr.le (by linarith))

end ExtendibilityPaper.TameNearbySourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbySourceEmbedding.exists_open_sourceEmbedding_witness_comparison,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.exists_open_macro_witness_embeddings] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
