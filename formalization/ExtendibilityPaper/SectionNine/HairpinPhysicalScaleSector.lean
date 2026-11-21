import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleSource
import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleCollar
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow

/-! Scale covariance of the two global bridge sectors. A tame point `p` at
radius `R` and its similar point at radius `s*R`, for the spin system and
for the system with all positions moved by the same similarity
`x ↦ c + s • L x`, have the same global separate and joint sectors up to
the literal relabeling of occurrences: working width `a` against `s*a`,
reference radius `r` against `s*r`, and the same labels of the half-collars.
The site labels, site bases and the global state are unchanged. The
completion of width `a` is identified with that of width `s*a` by scaling
only the signed collar coordinate; the visible region, the witness collar
and the labeled half-collars correspond, the last by the intrinsic
half-collar. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints
open FiniteEmbeddedWitness GeometricCollar HairpinSeedGeometry
universe u

section Ambient
variable {d : ℕ}

/-- The similarity `x ↦ c + s • L x` of the ambient space. -/
def ambientMetric (c : Ambient d) (s : ℝ) (hs : 0 < s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    MetricSimilarity (Ambient d) where
  toFun x := c + s • L x
  invFun y := L.symm (s⁻¹ • (y - c))
  left_inv x := by simp [hs.ne']
  right_inv y := by simp [hs.ne']
  ratio := s
  ratio_pos := hs
  dist_map x y := by rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le, L.dist_map]

@[simp] theorem ambientMetric_apply (c : Ambient d) (s : ℝ) (hs : 0 < s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) : ambientMetric c s hs L x = c + s • L x := rfl

@[simp] theorem ambientMetric_ratio (c : Ambient d) (s : ℝ) (hs : 0 < s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) : (ambientMetric c s hs L).ratio = s := rfl

end Ambient

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
  (c : Ambient d) (s : ℝ) (hs : 0 < s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)
  (S : MetricSimilarity (Ambient d)) (hS : ∀ x, S x = c + s • L x) (hSr : S.ratio = s)
  (p : Point b R)

section Unfold
variable {a r : ℝ} (ha : 0 ≤ a) (haR : a < R) (hr : 0 < r) (hrR : r ≤ R) (ends : Bool → Set N)

/-- The global separate sector is nonempty exactly when some state of the
information convex set has the embedded reference of the global state on
each labeled half-collar. -/
theorem globalSeparateSectorNonempty_iff_embedded :
    GlobalSeparateSectorNonempty σ p ha haR hr hrR ends ↔
      ∃ emb : ∀ i, InjOn (workingSource H p a ha haR).map (occurrence p a (ends i)),
        ∃ ρ : (workingSource H p a ha haR).RegionState (visibleRegion b a),
          ρ ∈ informationConvexOn (workingSource H p a ha haR)
            (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) (visibleRegion b a)
            (witnessRegion b a (2*r))
            (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) r hrR ∧
          ∀ i, ((workingSource H p a ha haR).restriction (occurrence_visible p a (ends i))).mapState ρ =
            embeddedReference (workingSource H p a ha haR) σ (emb i) := by
  constructor
  · rintro ⟨emb, ρ, hρ, hm⟩
    exact ⟨emb, ρ, hρ, fun i => (physical_marginal_iff_embedded _ σ (emb i) _ _).mp (hm i)⟩
  · rintro ⟨emb, ρ, hρ, hm⟩
    exact ⟨emb, ρ, hρ, fun i => (physical_marginal_iff_embedded _ σ (emb i) _ _).mpr (hm i)⟩

/-- The global joint sector is nonempty exactly when some state of the
information convex set has the embedded reference of the global state on
the union of the two labeled half-collars. -/
theorem globalJointSectorNonempty_iff_embedded :
    GlobalJointSectorNonempty σ p ha haR hr hrR ends ↔
      ∃ joint : InjOn (workingSource H p a ha haR).map
          (occurrence p a (ends false) ∪ occurrence p a (ends true)),
        ∃ ρ : (workingSource H p a ha haR).RegionState (visibleRegion b a),
          ρ ∈ informationConvexOn (workingSource H p a ha haR)
            (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) (visibleRegion b a)
            (witnessRegion b a (2*r))
            (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) r hrR ∧
          ((workingSource H p a ha haR).restriction
              (union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true)))).mapState ρ =
            embeddedReference (workingSource H p a ha haR) σ joint := by
  constructor
  · rintro ⟨joint, ρ, hρ, hm⟩
    exact ⟨joint, ρ, hρ, (physical_marginal_iff_embedded _ σ joint _ _).mp hm⟩
  · rintro ⟨joint, ρ, hρ, hm⟩
    exact ⟨joint, ρ, hρ, (physical_marginal_iff_embedded _ σ joint _ _).mpr hm⟩

end Unfold

section Completion
variable {a : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- The scaling of the completion carries each labeled half-collar of the
point to the labeled half-collar of the similar point. -/
theorem scaleHomeomorph_image_occurrence (S₀ : Set N) :
    scaleHomeomorph b s hs a '' occurrence p a S₀ =
      occurrence (Point.similarity c s hs L p) (s*a) S₀ := by
  unfold occurrence
  rw [halfCollar_similarity, image_image]
  exact image_congr fun x _ => scaleHomeomorph_original b s hs a x

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem scaleHomeomorph_image_witness (r : ℝ) :
    scaleHomeomorph b s hs a '' witnessRegion b a (2*r) = witnessRegion b (s*a) (2*(s*r)) := by
  rw [scaleHomeomorph_image_witnessRegion, mul_left_comm]

variable (ha : 0 ≤ a) (haR : a < R) (ha' : 0 ≤ s*a) (haR' : s*a < s*R)

include hS in
/-- The working source of the original point, pushed forward by the
similarity, is included in the working source of the similar point for the
moved system by the scaling of the completion. -/
def scaleEmbedding : SourceEmbedding (pushSource (workingSource H p a ha haR) S)
    (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR') where
  map := scaleHomeomorph b s hs a
  injective := (scaleHomeomorph b s hs a).injective
  physical z := (Point.similarity_completedMap c s hs L p a z).trans (hS _).symm

end Completion

section Family
variable {a r : ℝ} (ha : 0 ≤ a) (haR : a < R) (hr : 0 < r) (hrR : r ≤ R)
  (ha' : 0 ≤ s*a) (haR' : s*a < s*R) (hr' : 0 < s*r) (hrR' : s*r ≤ s*R)

include hS hSr in
/-- Covariance for an arbitrary family of marked sets in the visible
region, in embedded-reference form. -/
theorem working_sector_similarity_iff {ι : Type*} (K : ι → Set (Completion b a))
    (K' : ι → Set (Completion b (s*a))) (hK : ∀ i, scaleHomeomorph b s hs a '' K i = K' i)
    (hKV : ∀ i, K i ⊆ visibleRegion b a) (hKV' : ∀ i, K' i ⊆ visibleRegion b (s*a)) :
    (∃ emb' : ∀ i, InjOn (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR').map
          (K' i),
        ∃ ρ' : (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR').RegionState
            (visibleRegion b (s*a)),
          ρ' ∈ informationConvexOn
            (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR')
            (BallDataOn.ofGlobalState (H := moveSystem H S) (U := univ) (R := s*R) σ)
            (visibleRegion b (s*a)) (witnessRegion b (s*a) (2*(s*r)))
            (visibleRegion_subset_witnessRegion b (s*a) (mul_pos (by norm_num : (0:ℝ) < 2) hr'))
            (s*r) hrR' ∧
          ∀ i, ((workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR').restriction
              (hKV' i)).mapState ρ' =
            embeddedReference (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR')
              σ (emb' i)) ↔
      ∃ emb : ∀ i, InjOn (workingSource H p a ha haR).map (K i),
        ∃ ρ : (workingSource H p a ha haR).RegionState (visibleRegion b a),
          ρ ∈ informationConvexOn (workingSource H p a ha haR)
            (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) (visibleRegion b a)
            (witnessRegion b a (2*r))
            (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) r hrR ∧
          ∀ i, ((workingSource H p a ha haR).restriction (hKV i)).mapState ρ =
            embeddedReference (workingSource H p a ha haR) σ (emb i) := by
  have hsim : SimilarSource S (workingSource H p a ha haR) (pushSource (workingSource H p a ha haR) S) :=
    similarSource_pushSource _ S
  let e := scaleEmbedding (H := H) c s hs L S hS p ha haR ha' haR'
  have hemb : Topology.IsEmbedding e.map := (scaleHomeomorph b s hs a).isEmbedding
  have hV : e.map '' visibleRegion b a = visibleRegion b (s*a) :=
    scaleHomeomorph_image_visibleRegion b s hs a
  have hW : e.map '' witnessRegion b a (2*r) = witnessRegion b (s*a) (2*(s*r)) :=
    scaleHomeomorph_image_witness s hs r
  have hrr : s*r = S.ratio * r := by rw [hSr]
  have inj₁ (i : ι) : InjOn (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR').map
      (K' i) ↔ InjOn (pushSource (workingSource H p a ha haR) S).map (K i) := by
    rw [← hK i]
    exact embedding_injOn_iff e
  constructor
  · rintro ⟨emb', ρ', hρ', hm'⟩
    have emb₁ : ∀ i, InjOn (pushSource (workingSource H p a ha haR) S).map (K i) :=
      fun i => (inj₁ i).mp (emb' i)
    have emb : ∀ i, InjOn (workingSource H p a ha haR).map (K i) := fun i => hsim.injOn_iff.mp (emb₁ i)
    have step₁ := (embedding_sector_iff e σ hemb hrR'
      (BallDataOn.ofGlobalState (H := moveSystem H S) (U := univ) (R := s*R) σ)
      (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) K hKV K' hV hW hK
      (visibleRegion_subset_witnessRegion b (s*a) (mul_pos (by norm_num : (0:ℝ) < 2) hr')) hKV'
      emb₁ emb').mp ⟨ρ', hρ', hm'⟩
    obtain ⟨ρ, hρ, hm⟩ := (hsim.embedded_sector_iff σ hrr hrR hrR'
      (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) K hKV emb emb₁).mp step₁
    exact ⟨emb, ρ, hρ, hm⟩
  · rintro ⟨emb, ρ, hρ, hm⟩
    have emb₁ : ∀ i, InjOn (pushSource (workingSource H p a ha haR) S).map (K i) :=
      fun i => hsim.injOn_iff.mpr (emb i)
    have emb' : ∀ i, InjOn (workingSource (moveSystem H S) (Point.similarity c s hs L p) (s*a) ha' haR').map
        (K' i) := fun i => (inj₁ i).mpr (emb₁ i)
    have step₁ := (hsim.embedded_sector_iff σ hrr hrR hrR'
      (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) K hKV emb emb₁).mpr
      ⟨ρ, hρ, hm⟩
    obtain ⟨ρ', hρ', hm'⟩ := (embedding_sector_iff e σ hemb hrR'
      (BallDataOn.ofGlobalState (H := moveSystem H S) (U := univ) (R := s*R) σ)
      (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ) < 2) hr)) K hKV K' hV hW hK
      (visibleRegion_subset_witnessRegion b (s*a) (mul_pos (by norm_num : (0:ℝ) < 2) hr')) hKV'
      emb₁ emb').mpr step₁
    exact ⟨emb', ρ', hρ', hm'⟩

end Family

section Sectors
variable {a r a' r' : ℝ} (ends : Bool → Set N)

include hS hSr in
/-- **Scale covariance of the global separate sector.** For the similar
point and the moved system, at working width `a' = s*a` and reference
radius `r' = s*r`, the global separate sector on the same labeled
half-collars is nonempty exactly when it is for the original point and the
original system at width `a` and radius `r`. -/
theorem globalSeparateSectorNonempty_similarity_iff (hae : a' = s*a) (hre : r' = s*r)
    (ha : 0 ≤ a) (haR : a < R) (hr : 0 < r) (hrR : r ≤ R)
    (ha' : 0 ≤ a') (haR' : a' < s*R) (hr' : 0 < r') (hrR' : r' ≤ s*R) :
    GlobalSeparateSectorNonempty (H := moveSystem H S) σ (Point.similarity c s hs L p) ha' haR' hr' hrR' ends ↔
      GlobalSeparateSectorNonempty (H := H) σ p ha haR hr hrR ends := by
  subst hae
  subst hre
  rw [globalSeparateSectorNonempty_iff_embedded, globalSeparateSectorNonempty_iff_embedded]
  exact working_sector_similarity_iff σ c s hs L S hS hSr p ha haR hr hrR ha' haR' hr' hrR'
    (fun i => occurrence p a (ends i)) (fun i => occurrence (Point.similarity c s hs L p) (s*a) (ends i))
    (fun i => scaleHomeomorph_image_occurrence c s hs L p (ends i))
    (fun i => occurrence_visible p a (ends i))
    (fun i => occurrence_visible (Point.similarity c s hs L p) (s*a) (ends i))

include hS hSr in
/-- **Scale covariance of the global joint sector.** -/
theorem globalJointSectorNonempty_similarity_iff (hae : a' = s*a) (hre : r' = s*r)
    (ha : 0 ≤ a) (haR : a < R) (hr : 0 < r) (hrR : r ≤ R)
    (ha' : 0 ≤ a') (haR' : a' < s*R) (hr' : 0 < r') (hrR' : r' ≤ s*R) :
    GlobalJointSectorNonempty (H := moveSystem H S) σ (Point.similarity c s hs L p) ha' haR' hr' hrR' ends ↔
      GlobalJointSectorNonempty (H := H) σ p ha haR hr hrR ends := by
  subst hae
  subst hre
  rw [globalJointSectorNonempty_iff_embedded, globalJointSectorNonempty_iff_embedded]
  have h := working_sector_similarity_iff σ c s hs L S hS hSr p ha haR hr hrR ha' haR' hr' hrR'
    (fun _ : Unit => occurrence p a (ends false) ∪ occurrence p a (ends true))
    (fun _ : Unit => occurrence (Point.similarity c s hs L p) (s*a) (ends false) ∪
      occurrence (Point.similarity c s hs L p) (s*a) (ends true))
    (fun _ => by
      rw [image_union, scaleHomeomorph_image_occurrence, scaleHomeomorph_image_occurrence])
    (fun _ => union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true)))
    (fun _ => union_subset (occurrence_visible (Point.similarity c s hs L p) (s*a) (ends false))
      (occurrence_visible (Point.similarity c s hs L p) (s*a) (ends true)))
  constructor
  · rintro ⟨joint', ρ', hρ', hm'⟩
    obtain ⟨emb, ρ, hρ, hm⟩ := h.mp ⟨fun _ => joint', ρ', hρ', fun _ => hm'⟩
    exact ⟨emb (), ρ, hρ, hm ()⟩
  · rintro ⟨joint, ρ, hρ, hm⟩
    obtain ⟨emb', ρ', hρ', hm'⟩ := h.mpr ⟨fun _ => joint, ρ, hρ, fun _ => hm⟩
    exact ⟨emb' (), ρ', hρ', hm' ()⟩

end Sectors

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.ambientMetric,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.globalSeparateSectorNonempty_iff_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.globalJointSectorNonempty_iff_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.scaleHomeomorph_image_occurrence,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.scaleHomeomorph_image_witness,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.scaleEmbedding,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.working_sector_similarity_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.globalSeparateSectorNonempty_similarity_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.globalJointSectorNonempty_similarity_iff] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
