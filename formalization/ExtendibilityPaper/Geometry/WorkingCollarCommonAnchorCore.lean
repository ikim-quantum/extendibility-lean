import ExtendibilityPaper.Geometry.WorkingCollarCommonAnchor
import ExtendibilityPaper.Geometry.WorkingCollarNearbyDeepCover
import ExtendibilityPaper.Geometry.WorkingCollarReverseDeepGeneral

/-! One common reference core for the actual nearby source family. The same
constructed lift carries nearby depth-five cores into the reference depth-four
core and covers that core by nearby depth-three cores. -/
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

/-- Actual common-anchor embeddings with a fixed protected core. Every
geometric property holds on one open parameter neighborhood, without any
assumed comparison maps or deep-core inclusions. -/
theorem exists_open_common_anchor_core (p : Point b R) (r : ℝ)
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
      (∀ q : O, ∀ x, |(E (q,x)).val.2 - x.val.2| < r/4) ∧
      (∀ q : O, (fun x => E (q,x)) ''
          (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
        original b (8*r) '' deepOriginal p.collar (4*r)) ∧
      (∀ q : O, original b (8*r) '' deepOriginal p.collar (4*r) ⊆
        (fun x => E (q,x)) ''
          (original b (4*r) '' deepOriginal q.val.collar (3*r))) := by
  let L := p.nearbyCompletionLift (8*r) (4*r) (by linarith) (by linarith)
    hR (9*r) (by linarith)
  obtain ⟨U,hU,hpU,hUe⟩ := p.exists_open_completed_lift_embedding_cover
    (8*r) (4*r) (7*r/2) (by linarith) (by linarith) (by linarith) hR L
  obtain ⟨V,hV,hpV,hVh⟩ := p.exists_open_completed_lift_height
    (8*r) (4*r) (by linarith) (by linarith) L (by linarith : 0 < r/4)
  obtain ⟨D,hD,hpD,hDd⟩ := p.exists_open_completed_lift_deep_cover
    (8*r) (4*r) (3*r) (4*r) (by linarith) (by linarith) hR
    (by linarith) (by linarith) (by linarith) L
  let W := (U ∩ V) ∩ D
  have hW : IsOpen W := (hU.inter hV).inter hD
  have hpW : p ∈ W := ⟨⟨hpU,hpV⟩,hpD⟩
  have hm (q : W) : q.val.completedContinuous (4*r) ∈ L.maps :=
    (hUe q.val q.property.1.1).choose
  let φ : W → L.maps := fun q => ⟨q.val.completedContinuous (4*r),hm q⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous (by linarith : 0 ≤ 4*r)).comp
      continuous_subtype_val).subtype_mk _
  let E₀ : W × Completion b (4*r) → Completion b (8*r) :=
    fun qx => L.lift (φ qx.1,qx.2)
  have hE₀ : Continuous E₀ :=
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hemb (q : W) : IsClosedEmbedding (fun x => E₀ (q,x)) :=
    (hUe q.val q.property.1.1).choose_spec.1
  have hphysical (q : W) (x : Completion b (4*r)) :
      p.completedMap (8*r) (E₀ (q,x)) = q.val.completedMap (4*r) x :=
    L.physical (φ q,x)
  have hbase (x : Completion b (4*r)) :
      E₀ (⟨p,hpW⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x :=
    L.base_lift x
  obtain ⟨O,hO,hp,hOW,hreverse⟩ := p.exists_open_reverse_deep_five_four
    r hr hR W hW hpW E₀ hE₀ hphysical hbase (fun q => (hemb q).injective)
  let j : O → W := fun q => ⟨q.val,hOW q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let E : O × Completion b (4*r) → Completion b (8*r) := fun qx => E₀ (j qx.1,qx.2)
  refine ⟨O,hO,hp,E,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hE₀.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  · intro q
    exact hemb (j q)
  · intro q x
    exact hphysical (j q) x
  · intro x
    exact hbase x
  · intro q
    exact (hUe q.val (j q).property.1.1).choose_spec.2
  · intro q x
    obtain ⟨hq,hh⟩ := hVh q.val (j q).property.1.2
    exact hh x
  · intro q
    exact hreverse q
  · intro q
    obtain ⟨hq,hh⟩ := hDd q.val (j q).property.2
    exact hh

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_common_anchor_core do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Common protected-core construction depends on forbidden axiom {ax}"
