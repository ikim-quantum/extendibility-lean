import ExtendibilityPaper.SectionNine.BridgeGeometricCollarMarginal
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarReferenceScale

/-! Endpoint identification for the annular propagation theorem. All
source occurrences, ambient references, and the local consistency radius
are compared on the actual buffered completion of the bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness
universe u
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q a r : ℝ} (p : Point b R)
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
  (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrQ : r≤Q) (hQR : Q≤R)
  (guard : p.HasDataBuffer U a) (ends : Bool → Set N)
  (C : Bool → Set (Completion b a))
local notation "S" => workingSource H p a ha haR
local notation "K" => (fun i => occurrence p a (ends i))
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "vw" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "consistent" => informationConvexOn S (BallDataOn.ofFiniteState (R:=Q) hU σ) V W vw r hrQ
variable (sub : ∀ i, C i ⊆ occurrence p a (ends i))
  (same : ∀ i, (workingSource H p a ha haR).regionSites (C i)=
    (workingSource H p a ha haR).regionSites (occurrence p a (ends i)))
local notation "inc" => (fun i => occurrence_visible p a (ends i))

include guard same in
theorem separate_endpoint_iff (emb : ∀ i, InjOn (S).map (K i)) (window : ∀ i, (S).map '' K i⊆U)
    (ρ : (S).RegionState V) :
    ρ∈separateSector hU σ p ha haR hr (hrQ.trans hQR) ends emb window ↔
    ρ∈consistent ∧ ∀i, ((S).restriction ((sub i).trans (inc i))).mapState ρ =
      (toSource S ((emb i).mono (sub i)) hU ((image_mono (sub i)).trans (window i))).mapState σ := by
  unfold separateSector
  change (_ ∧ _) ↔ _
  rw [buffered_convex_scale S hU σ hr hrQ hQR guard vw]
  exact and_congr_right (fun _ => forall_congr' (fun i =>
    (vacuum_iff_same_register S (sub i) (inc i) (same i) (emb i) hU (window i) ρ σ).symm))

include guard same in
theorem joint_endpoint_iff (emb : InjOn (S).map (K false ∪ K true))
    (window : (S).map '' (K false ∪ K true) ⊆ U) (ρ : (S).RegionState V) :
    let jv := union_subset (inc false) (inc true)
    let inner := union_subset_union (sub false) (sub true)
    ρ∈jointSector hU σ p ha haR hr (hrQ.trans hQR) ends emb window ↔
    ρ∈consistent ∧ ((S).restriction (inner.trans jv)).mapState ρ =
      (toSource S (emb.mono inner) hU ((image_mono inner).trans window)).mapState σ := by
  dsimp only
  unfold jointSector
  change (_ ∧ _) ↔ _
  rw [buffered_convex_scale S hU σ hr hrQ hQR guard vw]
  exact and_congr_right (fun _ => (joint_vacuum_iff_same_register S sub
    (union_subset (inc false) (inc true)) same emb hU window ρ σ).symm)

end ExtendibilityPaper.SectionNine.GeometricCollar
