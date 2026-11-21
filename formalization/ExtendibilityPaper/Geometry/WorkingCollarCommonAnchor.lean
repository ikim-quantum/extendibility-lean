import ExtendibilityPaper.Geometry.WorkingCollarNearbyHeight

/-! One actual jointly continuous source embedding family into a common
reference completion. Uniform coverage and height control allow all pairwise
comparisons to use the inverses of these same maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A common anchor for all nearby parameters: each entire width-four
completion embeds physically into the fixed width-eight completion, covers
the fixed width-seven-halves completion, and moves source height by less than `r/4`.
The maps and the neighborhood are constructed before any quantum data. -/
theorem exists_open_common_anchor (p : Point b R) (r : ℝ)
    (hr : 0 < r) (hR : 8*r < R) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (E : O × Completion b (4*r) → Completion b (8*r)),
      Continuous E ∧
      (∀ q : O, IsClosedEmbedding (fun x => E (q,x))) ∧
      (∀ q : O, ∀ x, p.completedMap (8*r) (E (q,x)) =
        q.val.completedMap (4*r) x) ∧
      (∀ x, E (⟨p,hp⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x) ∧
      (∀ q : O, range (inclusion (b := b) (by linarith : 7*r/2 ≤ 8*r)) ⊆
        range (fun x => E (q,x))) ∧
      (∀ q : O, ∀ x, |(E (q,x)).val.2 - x.val.2| < r/4) := by
  let L := p.nearbyCompletionLift (8*r) (4*r) (by linarith) (by linarith)
    hR (9*r) (by linarith)
  obtain ⟨U,hU,hpU,hUe⟩ := p.exists_open_completed_lift_embedding_cover
    (8*r) (4*r) (7*r/2) (by linarith) (by linarith) (by linarith) hR L
  obtain ⟨V,hV,hpV,hVh⟩ := p.exists_open_completed_lift_height
    (8*r) (4*r) (by linarith) (by linarith) L (by linarith : 0 < r/4)
  let O := U ∩ V
  have hp : p ∈ O := ⟨hpU,hpV⟩
  have hm (q : O) : q.val.completedContinuous (4*r) ∈ L.maps :=
    (hUe q.val q.property.1).choose
  let φ : O → L.maps := fun q => ⟨q.val.completedContinuous (4*r),hm q⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous (by linarith : 0 ≤ 4*r)).comp
      continuous_subtype_val).subtype_mk _
  let E : O × Completion b (4*r) → Completion b (8*r) :=
    fun qx => L.lift (φ qx.1,qx.2)
  refine ⟨O,hU.inter hV,hp,E,?_,?_,?_,?_,?_,?_⟩
  · exact L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  · intro q
    exact (hUe q.val q.property.1).choose_spec.1
  · intro q x
    exact L.physical (φ q,x)
  · intro x
    exact L.base_lift x
  · intro q
    exact (hUe q.val q.property.1).choose_spec.2
  · intro q x
    obtain ⟨hq,hh⟩ := hVh q.val q.property.2
    exact hh x

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_common_anchor do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Common-anchor construction depends on forbidden axiom {ax}"
