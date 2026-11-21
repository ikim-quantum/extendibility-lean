import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverCompact
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverCompletion
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletionEmbedding

/-! Nearby physical lifts of a larger compact source cover a fixed strictly
smaller completed source. The proof uses actual local physical surjectivity
and identifies each preimage inside its own source sheet. -/
noncomputable section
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

/-- Any constructed nearby lift covers the fixed smaller completed source
on an actual open neighborhood of the base parameter. -/
theorem exists_open_completed_lift_cover (p : Point b R)
    (a c e : ℝ) (he : 0 ≤ e) (hec : e < c) (hca : c ≤ a) (haR : a < R)
    {margin : Set (Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (inclusionContinuous hca)
      (p.completedContinuous c) margin) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.completedContinuous c ∈ L.maps,
        range (inclusion (b := b) (hec.le.trans hca)) ⊆
          range (L.map ⟨q.completedContinuous c,hq⟩) := by
  have hc : 0 < c := he.trans_lt hec
  have ha : 0 < a := hc.trans_le hca
  let W : Set (Point b R) := (fun q => q.completedContinuous c) ⁻¹' L.maps
  have hW : IsOpen W := L.open_maps.preimage (continuous_completedContinuous hc.le)
  let pW : W := ⟨p,L.base_mem⟩
  let φ : W → L.maps := fun q => ⟨q.val.completedContinuous c,q.property⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc.le).comp continuous_subtype_val).subtype_mk _
  let F : W → Completion b c → Completion b a := fun q => L.map (φ q)
  have hF : Continuous (fun qx : W × Completion b c => F qx.1 qx.2) :=
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hphysical (q : W) (x : Completion b c) :
      p.completedMap a (F q x) = q.val.completedMap c x := L.physical (φ q,x)
  have hbase (x : Completion b c) : F pW x = inclusion hca x := L.base_lift x
  have hlocal (z : Completion b e) :
      ∃ O ∈ 𝓝 (inclusion (hec.le.trans hca) z), ∀ᶠ q in 𝓝 pW, O ⊆ range (F q) := by
    let x : Completion b c := inclusion hec.le z
    have hx : -c < x.val.2 :=
      lt_of_lt_of_le (neg_lt_neg hec) (height_lower_bound he z)
    have hs : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (pW.val.completedMap c x),
        ∀ᶠ q in 𝓝 pW, SurjOn (q.val.completedMap c) U V := by
      intro U hU
      obtain ⟨V,hV,hVs⟩ := p.completed_uniform_surjOn c hc (hca.trans_lt haR) x hx U hU
      exact ⟨V,hV,continuous_subtype_val.continuousAt (x := pW) hVs⟩
    have h := exists_eventual_local_range_cover (p.completedMap a)
      (p.continuous_completedMap a) (p.completedMap_isLocallyInjective a ha.le haR)
      (fun q : W => q.val.completedMap c) F hF hphysical pW x hs
    simpa only [hbase,inclusion_trans,x] using h
  have hh := eventually_range_cover_of_compact F
    (inclusion (b := b) (hec.le.trans hca)) (WorkingCollar.continuous_inclusion _) pW hlocal
  obtain ⟨V,hVsub,hVo,hpV⟩ := mem_nhds_iff.mp hh
  refine ⟨Subtype.val '' V,hW.isOpenEmbedding_subtypeVal.isOpenMap _ hVo,
    ⟨pW,hpV,rfl⟩,?_⟩
  rintro q ⟨qW,hqW,rfl⟩
  exact ⟨qW.property,hVsub hqW⟩

/-- Coverage and injectivity hold simultaneously, with both derived from
the actual parameter topology and strict collar separation. -/
theorem exists_open_completed_lift_embedding_cover (p : Point b R)
    (a c e : ℝ) (he : 0 ≤ e) (hec : e < c) (hca : c ≤ a) (haR : a < R)
    {margin : Set (Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (inclusionContinuous hca)
      (p.completedContinuous c) margin) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.completedContinuous c ∈ L.maps,
        IsClosedEmbedding (L.map ⟨q.completedContinuous c,hq⟩) ∧
        range (inclusion (b := b) (hec.le.trans hca)) ⊆
          range (L.map ⟨q.completedContinuous c,hq⟩) := by
  obtain ⟨U,hU,hpU,hUc⟩ := p.exists_open_completed_lift_cover a c e he hec hca haR L
  obtain ⟨V,hV,hpV,hVe⟩ := p.exists_open_completed_lift_embeddings a c
    (he.trans hec.le) hca (hca.trans_lt haR) L
  refine ⟨U∩V,hU.inter hV,⟨hpU,hpV⟩,?_⟩
  intro q hq
  obtain ⟨hqL,hqc⟩ := hUc q hq.1
  obtain ⟨hqL',hqe⟩ := hVe q hq.2
  exact ⟨hqL,hqe,hqc⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point
