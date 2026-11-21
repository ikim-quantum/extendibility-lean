import ExtendibilityPaper.Geometry.WorkingCollarNearbyEmbeddingChart

/-!
# The nearby source lifts are embeddings in an actual C¹ neighborhood

The topology of tame parameters gives common injective source charts. The
joint continuity of the already constructed physical lift and compactness
then exclude collisions between separated source points.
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

/-- Every constructed continuous inverse family becomes a family of source
embeddings after shrinking to an actual C¹ neighborhood of the base immersion. -/
theorem exists_open_lift_embeddings (p : Point b R) (a : ℝ)
    {margin : Set (WorkingCollar.Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (WorkingCollar.originalContinuous b a)
      p.mapContinuous margin) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.mapContinuous ∈ L.maps,
        IsClosedEmbedding (L.map ⟨q.mapContinuous, hq⟩) := by
  let W : Set (Point b R) := mapContinuous ⁻¹' L.maps
  have hW : IsOpen W := L.open_maps.preimage continuous_mapContinuous
  let pW : W := ⟨p, L.base_mem⟩
  let φ : W → L.maps := fun q => ⟨q.val.mapContinuous, q.property⟩
  have hφ : Continuous φ := (continuous_mapContinuous.comp continuous_subtype_val).subtype_mk _
  let F : W → M → WorkingCollar.Completion b a := fun q => L.map (φ q)
  have hF : Continuous (fun qx : W × M => F qx.1 qx.2) :=
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hphysical (q : W) (x : M) : p.completedMap a (F q x) = q.val.f.map x :=
    L.physical (φ q, x)
  have hbase (x : M) : F pW x = WorkingCollar.original b a x := L.base_lift x
  have hbasei : Function.Injective (F pW) := by
    intro x y hxy
    apply WorkingCollar.original_injective b a
    simpa only [hbase] using hxy
  have hlocal : ∀ x : M, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ q in 𝓝 pW, InjOn (F q) U := by
    intro x
    obtain ⟨U, hU, hx, hi⟩ := p.exists_uniform_local_injective x
    refine ⟨U, hU, hx, ?_⟩
    have hh : ∀ᶠ q in 𝓝 pW, InjOn q.val.f.map U :=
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

/-- Genuine tame immersions sufficiently close in C¹ embed in the fixed
working completion, with their physical coordinate map unchanged. -/
theorem exists_open_nearby_embeddings (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R) (δ : ℝ) (hδ : 0 < δ) :
    let L := p.nearbyLift a ha haR δ hδ
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.mapContinuous ∈ L.maps,
        IsClosedEmbedding (L.map ⟨q.mapContinuous, hq⟩) :=
  p.exists_open_lift_embeddings a (p.nearbyLift a ha haR δ hδ)

/-- A single jointly continuous family of genuine source embeddings on an
open C¹ neighborhood, with exact physical coordinates and collar margin. -/
theorem exists_open_embedded_lift (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (lift : U × M → WorkingCollar.Completion b a),
      Continuous lift ∧
      (∀ q : U, IsClosedEmbedding (fun x => lift (q, x))) ∧
      (∀ q : U, ∀ x, p.completedMap a (lift (q, x)) = q.val.f.map x) ∧
      (∀ x, lift (⟨p, hp⟩, x) = WorkingCollar.original b a x) ∧
      (∀ q : U, ∀ x, -δ < (lift (q, x)).val.2) := by
  let L := p.nearbyLift a ha haR δ hδ
  obtain ⟨U, hU, hp, hUe⟩ := p.exists_open_lift_embeddings a L
  have hm (q : U) : q.val.mapContinuous ∈ L.maps := (hUe q.val q.property).choose
  let φ : U → L.maps := fun q => ⟨q.val.mapContinuous, hm q⟩
  have hφ : Continuous φ := (continuous_mapContinuous.comp continuous_subtype_val).subtype_mk _
  let lift : U × M → WorkingCollar.Completion b a := fun qx => L.lift (φ qx.1, qx.2)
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
