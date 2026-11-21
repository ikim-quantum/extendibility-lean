import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletion
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalCompletion
import ExtendibilityPaper.Geometry.WorkingCollarNearbyEmbeddingSupport

/-!
# Entire nearby completed witnesses embed in a fixed wider source

The uniform local injectivity of the actual completed physical maps combines
with compactness and the constructed joint physical lift to exclude all
collisions. This includes the original seam and the closed outer boundary.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Any of the constructed completed-source lifts is an embedding on an
actual open neighborhood of its base tame parameter. -/
theorem exists_open_completed_lift_embeddings (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (hcR : c < R)
    {margin : Set (WorkingCollar.Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (WorkingCollar.inclusionContinuous hca)
      (p.completedContinuous c) margin) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.completedContinuous c ∈ L.maps,
        IsClosedEmbedding (L.map ⟨q.completedContinuous c, hq⟩) := by
  let W : Set (Point b R) := (fun q => q.completedContinuous c) ⁻¹' L.maps
  have hW : IsOpen W := L.open_maps.preimage (continuous_completedContinuous hc)
  let pW : W := ⟨p, L.base_mem⟩
  let φ : W → L.maps := fun q => ⟨q.val.completedContinuous c, q.property⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc).comp continuous_subtype_val).subtype_mk _
  let F : W → WorkingCollar.Completion b c → WorkingCollar.Completion b a :=
    fun q => L.map (φ q)
  have hF : Continuous (fun qx : W × WorkingCollar.Completion b c => F qx.1 qx.2) :=
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hphysical (q : W) (x : WorkingCollar.Completion b c) :
      p.completedMap a (F q x) = q.val.completedMap c x := L.physical (φ q, x)
  have hbase (x : WorkingCollar.Completion b c) :
      F pW x = WorkingCollar.inclusion hca x := L.base_lift x
  have hbasei : Function.Injective (F pW) := by
    intro x y hxy
    apply WorkingCollar.inclusion_injective hca
    simpa only [hbase] using hxy
  have hlocal : ∀ x : WorkingCollar.Completion b c,
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ q in 𝓝 pW, InjOn (F q) V := by
    intro x
    obtain ⟨V, hV, hx, hi⟩ := p.exists_uniform_completed_local_injective c hc hcR x
    refine ⟨V, hV, hx, ?_⟩
    have hh : ∀ᶠ q in 𝓝 pW, InjOn (q.val.completedMap c) V :=
      continuous_subtype_val.continuousAt (x := pW) hi
    filter_upwards [hh] with q hq
    intro y hy z hz hyz
    apply hq hy hz
    have h := congrArg (p.completedMap a) hyz
    simpa only [hphysical] using h
  have hi := eventually_injective_of_compact_local F hF pW hbasei hlocal
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hi
  refine ⟨Subtype.val '' V, hW.isOpenEmbedding_subtypeVal.isOpenMap _ hV,
    ⟨pW, hpV, rfl⟩, ?_⟩
  rintro q ⟨qW, hqW, rfl⟩
  exact ⟨qW.property, (L.map (φ qW)).continuous.isClosedEmbedding (hVsub hqW)⟩

/-- The full smaller witness, including its boundary, embeds in the fixed
wider source for every nearby tame parameter. Its physical map is exact. -/
theorem exists_open_completed_embedded_lift (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c < a) (haR : a < R)
    (δ : ℝ) (hcδ : c < δ) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (lift : U × WorkingCollar.Completion b c → WorkingCollar.Completion b a),
      Continuous lift ∧
      (∀ q : U, IsClosedEmbedding (fun x => lift (q, x))) ∧
      (∀ q : U, ∀ x, p.completedMap a (lift (q, x)) = q.val.completedMap c x) ∧
      (∀ x, lift (⟨p, hp⟩, x) = WorkingCollar.inclusion hca.le x) ∧
      (∀ q : U, ∀ x, -δ < (lift (q, x)).val.2) := by
  let L := p.nearbyCompletionLift a c hc hca haR δ hcδ
  obtain ⟨U, hU, hp, hUe⟩ :=
    p.exists_open_completed_lift_embeddings a c hc hca.le (hca.trans haR) L
  have hm (q : U) : q.val.completedContinuous c ∈ L.maps := (hUe q.val q.property).choose
  let φ : U → L.maps := fun q => ⟨q.val.completedContinuous c, hm q⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc).comp continuous_subtype_val).subtype_mk _
  let lift : U × WorkingCollar.Completion b c → WorkingCollar.Completion b a :=
    fun qx => L.lift (φ qx.1, qx.2)
  refine ⟨U, hU, hp, lift,
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd), ?_, ?_, ?_, ?_⟩
  · intro q
    exact (hUe q.val q.property).choose_spec
  · intro q x
    exact L.physical (φ q, x)
  · intro x
    exact L.base_lift x
  · intro q x
    exact L.map_margin (φ q) x

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_embeddings,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_embedded_lift] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
