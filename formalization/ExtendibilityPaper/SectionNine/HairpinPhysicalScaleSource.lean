import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleMicro
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedRestriction
import ExtendibilityPaper.Quantum.ImmersedSourceConsistency

/-! Scale covariance of the reference constraints on an immersed source.
Two sources with the same source space, over a spin system and over its
image under a positive similarity, have physical maps differing by that
similarity (any bijection multiplying distances by one positive ratio).
The occurrences are the same pairs of a site label and a source
point, so every source region has the same tensor factors and the same
site bases. Ball sections of radius `r` correspond to ball sections of
radius `c*r` with the same source patch. The reference of the one global
state on a physically embedded source set is carried to itself. Hence
the information convex sets against the global reference at radii `r` and
`c*r`, and the physical marginal equations on embedded sets, correspond
exactly under the literal relabeling of occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open Geometry ImmersedConstraints FiniteSystem FiniteEmbeddedWitness HairpinSeedGeometry
universe u v w z

section Abstract
variable {Ω : Type*} [DecidableEq Ω] {K : Ω → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- Two coordinate readings of the marginals of one global state on equal
finite sets agree as soon as the coordinate changes do. -/
theorem reindex_state_congr (σ : GlobalState K) {B : Type*} [Fintype B] [DecidableEq B]
    {S S' : Finset Ω} (h : S = S') (e : Basis K S ≃ B) (e' : Basis K S' ≃ B)
    (he : ∀ ψ : Basis K S', e (fun i => ψ ⟨i.val, h ▸ i.property⟩) = e' ψ) :
    (QChannel.reindex e).mapState (σ.state S) = (QChannel.reindex e').mapState (σ.state S') := by
  subst h
  have hee : e = e' := Equiv.ext he
  subst hee
  rfl

theorem reindex_trans_state {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (e : α ≃ β) (f : β ≃ γ) (τ : QState α) :
    (QChannel.reindex (e.trans f)).mapState τ =
      (QChannel.reindex f).mapState ((QChannel.reindex e).mapState τ) := by
  apply QState.ext
  ext i j
  change (QChannel.reindex (e.trans f)).toLinearMap τ.val i j =
    (QChannel.reindex f).toLinearMap ((QChannel.reindex e).toLinearMap τ.val) i j
  simp [QChannel.reindex, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

end Abstract

section General
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {Q : Type w} [TopologicalSpace Q] [CompactSpace Q] (s : Source H Q)
variable (σ : GlobalState H.siteBasis)

omit [ProperSpace E] [CompactSpace Q] in
/-- The physical image of the patch of a ball section is its ball. -/
theorem image_patch {c : E} {r : ℝ} (β : BallSection s c r) : s.map '' β.patch = ball c r := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact β.map_mem_ball hx
  · exact branch_ball_subset s β Subset.rfl

/-- The branch reference of a global state is its embedded reference on
the patch of the branch, whatever the data radius and admitted domain. -/
theorem reference_ofGlobalState_eq_embedded {c : E} {r R : ℝ} {U : Set E} (β : BallSection s c r)
    (hr : r ≤ R) (hc : ball c R ⊆ U) :
    β.reference (BallDataOn.ofGlobalState (U := U) (R := R) σ) hr hc =
      embeddedReference s σ β.map_injective_on_patch := by
  unfold BallSection.reference embeddedReference
  rw [GlobalSeed.ofGlobalState_reference]
  have hS : H.regionSites (ball c r) isBounded_ball =
      H.regionSites (s.map '' β.patch)
        ((isCompact_range s.continuous_map).isBounded.subset (image_subset_range s.map β.patch)) := by
    ext i
    rw [H.mem_regionSites, H.mem_regionSites, image_patch]
  refine reindex_state_congr σ hS β.basisEquiv.symm (basisEquiv s β.map_injective_on_patch _).symm ?_
  intro ψ
  funext i
  rw [β.basisEquiv_symm_apply, FiniteEmbeddedWitness.basisEquiv_symm_apply]
  rfl

/-- The source sets that are patches of ball sections of a given radius. -/
def IsBranchPatch (r : ℝ) (P : Set Q) : Prop := ∃ c : E, ∃ β : BallSection s c r, β.patch = P

/-- Consistency with the references of a global state on the whole space,
in terms of source sets only: on every branch patch inside the witness the
marginal is the embedded reference of the global state. -/
theorem isConsistentOn_ofGlobalState_iff {R r : ℝ} (hr : r ≤ R) {W : Set Q} (η : s.RegionState W) :
    IsConsistentOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) W r hr η ↔
      ∀ (P : Set Q) (hPW : P ⊆ W) (hi : InjOn s.map P), IsBranchPatch s r P →
        (s.restriction hPW).mapState η = embeddedReference s σ hi := by
  constructor
  · rintro h P hPW hi ⟨c, β, rfl⟩
    have hq := h ⟨c, β, hPW, subset_univ _⟩
    exact Eq.trans hq (reference_ofGlobalState_eq_embedded s σ β hr (subset_univ _))
  · intro h q
    exact Eq.trans (h q.branch.patch q.patch_subset q.branch.map_injective_on_patch
      ⟨q.center, q.branch, rfl⟩)
      (reference_ofGlobalState_eq_embedded s σ q.branch hr q.data_admitted).symm

/-- A physical marginal equation on an embedded source set says that the
state is the embedded reference. -/
theorem physical_marginal_iff_embedded {A : Set Q} (hi : InjOn s.map A)
    (hb : Bornology.IsBounded (s.map '' A)) (ρ : s.RegionState A) :
    (toPhysical s hi hb).mapState ρ = σ.state (H.regionSites (s.map '' A) hb) ↔
      ρ = embeddedReference s σ hi := by
  constructor
  · intro h
    have back := congrArg (fromPhysical s hi hb).mapState h
    have inv : (fromPhysical s hi hb).mapState ((toPhysical s hi hb).mapState ρ) = ρ :=
      QState.ext (reindex_inverse_apply (basisEquiv s hi hb).symm ρ.val)
    rwa [inv] at back
  · intro h
    rw [h]
    exact toPhysical_fromPhysical s hi hb _

end General

section Embedding
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t) (σ : GlobalState H.siteBasis)

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
/-- An injective inclusion of sources preserving positions: the target is
physically embedded on the image exactly when the source is on the set. -/
theorem embedding_injOn_iff {K : Set P} : InjOn t.map (e.map '' K) ↔ InjOn s.map K := by
  constructor
  · exact FiniteEmbeddedSourceNaturality.source_injOn e K
  · rintro hi _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg e.map (hi hx hy (by simpa only [e.physical] using h))

/-- The embedded reference of the global state in the coordinates of the
image of an embedded source set. -/
theorem toTarget_embeddedReference {K : Set P} (hi : InjOn s.map K) (ht : InjOn t.map (e.map '' K)) :
    (e.toTarget K).mapState (embeddedReference s σ hi) = embeddedReference t σ ht := by
  rw [← reference_embedded_parent s σ t e K ht, e.toTarget_fromTarget_state]

/-- A state in the information convex set with embedded references on a
family of marked sets exists for the source exactly when one exists for the
target on the image sets. The image sets are named separately. -/
theorem embedding_sector_iff {ι : Type*} (he : Topology.IsEmbedding e.map) {R r : ℝ} (hr : r ≤ R)
    {U : Set E} (data : BallDataOn H U R) {V W : Set P} (hVW : V ⊆ W) (K : ι → Set P)
    (hKV : ∀ i, K i ⊆ V) {V' W' : Set Q} (K' : ι → Set Q) (hV : e.map '' V = V')
    (hW : e.map '' W = W') (hK : ∀ i, e.map '' K i = K' i) (hVW' : V' ⊆ W') (hKV' : ∀ i, K' i ⊆ V')
    (hi : ∀ i, InjOn s.map (K i)) (hi' : ∀ i, InjOn t.map (K' i)) :
    (∃ ρ' : t.RegionState V', ρ' ∈ informationConvexOn t data V' W' hVW' r hr ∧
        ∀ i, (t.restriction (hKV' i)).mapState ρ' = embeddedReference t σ (hi' i)) ↔
      ∃ ρ : s.RegionState V, ρ ∈ informationConvexOn s data V W hVW r hr ∧
        ∀ i, (s.restriction (hKV i)).mapState ρ = embeddedReference s σ (hi i) := by
  subst hV
  subst hW
  obtain rfl : K' = fun i => e.map '' K i := funext fun i => (hK i).symm
  constructor
  · rintro ⟨ρ', hρ', hm⟩
    refine ⟨(e.fromTarget V).mapState ρ', ?_, fun i => ?_⟩
    · apply (e.informationConvexOn_toTarget_iff he data V W hVW hr _).mpr
      rw [e.toTarget_fromTarget_state]
      exact hρ'
    · rw [e.restriction_fromTarget_state (hKV i)]
      have h1 : (t.restriction (image_mono (hKV i))).mapState ρ' = embeddedReference t σ (hi' i) := hm i
      rw [h1]
      exact reference_embedded_parent s σ t e (K i) (hi' i)
  · rintro ⟨ρ, hρ, hm⟩
    refine ⟨(e.toTarget V).mapState ρ,
      (e.informationConvexOn_toTarget_iff he data V W hVW hr ρ).mp hρ, fun i => ?_⟩
    have h1 := e.restriction_toTarget_state (hKV i) ρ
    rw [hm i] at h1
    exact h1.trans (toTarget_embeddedReference e σ (hi i) (hi' i))

end Embedding

section Metric
variable {E : Type u} [MetricSpace E]

/-- A bijection of a metric space multiplying all distances by one positive
ratio. The point maps of composites are composites of the point maps. -/
structure MetricSimilarity (E : Type u) [MetricSpace E] where
  toFun : E → E
  invFun : E → E
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  ratio : ℝ
  ratio_pos : 0 < ratio
  dist_map : ∀ x y, dist (toFun x) (toFun y) = ratio * dist x y

namespace MetricSimilarity
variable (S : MetricSimilarity E)

instance : CoeFun (MetricSimilarity E) (fun _ => E → E) := ⟨toFun⟩

/-- The inverse, with the inverse ratio. -/
def symm : MetricSimilarity E where
  toFun := S.invFun
  invFun := S.toFun
  left_inv := S.right_inv
  right_inv := S.left_inv
  ratio := S.ratio⁻¹
  ratio_pos := inv_pos.mpr S.ratio_pos
  dist_map x y := by
    have h := S.dist_map (S.invFun x) (S.invFun y)
    rw [S.right_inv, S.right_inv] at h
    rw [h, inv_mul_cancel_left₀ S.ratio_pos.ne']

/-- First `S`, then `S'`. -/
def trans (S S' : MetricSimilarity E) : MetricSimilarity E where
  toFun x := S'.toFun (S.toFun x)
  invFun x := S.invFun (S'.invFun x)
  left_inv x := by rw [S'.left_inv, S.left_inv]
  right_inv x := by rw [S.right_inv, S'.right_inv]
  ratio := S.ratio * S'.ratio
  ratio_pos := mul_pos S.ratio_pos S'.ratio_pos
  dist_map x y := by rw [S'.dist_map, S.dist_map]; ring

@[simp] theorem symm_ratio : S.symm.ratio = S.ratio⁻¹ := rfl
@[simp] theorem trans_ratio (S S' : MetricSimilarity E) : (S.trans S').ratio = S.ratio * S'.ratio := rfl
@[simp] theorem trans_apply (S S' : MetricSimilarity E) (x : E) : S.trans S' x = S' (S x) := rfl
@[simp] theorem symm_apply_apply (x : E) : S.symm (S x) = x := S.left_inv x
@[simp] theorem apply_symm_apply (x : E) : S (S.symm x) = x := S.right_inv x

theorem dist_apply (x y : E) : dist (S x) (S y) = S.ratio * dist x y := S.dist_map x y

theorem injective : Function.Injective S := Function.LeftInverse.injective S.symm_apply_apply

theorem surjective : Function.Surjective S := Function.RightInverse.surjective S.apply_symm_apply

theorem continuous : Continuous S := by
  have h : LipschitzWith ⟨S.ratio, S.ratio_pos.le⟩ S :=
    LipschitzWith.of_dist_le_mul fun x y => (S.dist_map x y).le
  exact h.continuous

/-- The similarity as a homeomorphism. -/
def toHomeomorph : E ≃ₜ E where
  toFun := S
  invFun := S.symm
  left_inv := S.symm_apply_apply
  right_inv := S.apply_symm_apply
  continuous_toFun := S.continuous
  continuous_invFun := S.symm.continuous

theorem mem_ball_apply {x y : E} {r : ℝ} : S y ∈ ball (S x) (S.ratio * r) ↔ y ∈ ball x r := by
  rw [mem_ball, mem_ball, S.dist_apply, mul_lt_mul_iff_right₀ S.ratio_pos]

/-- The ball about an image center is homeomorphic to the original ball. -/
def ballHomeomorph (c : E) (r : ℝ) : ball (S c) (S.ratio * r) ≃ₜ ball c r :=
  S.symm.toHomeomorph.subtype (fun y => by
    change y ∈ ball (S c) (S.ratio * r) ↔ S.symm y ∈ ball c r
    rw [← S.mem_ball_apply (x := c) (y := S.symm y) (r := r), S.apply_symm_apply])

@[simp] theorem ballHomeomorph_val (c : E) (r : ℝ) (y : ball (S c) (S.ratio * r)) :
    (S.ballHomeomorph c r y).val = S.symm y.val := rfl

/-- The ball about the preimage of a center is homeomorphic to the scaled ball. -/
def ballHomeomorph' (c' : E) (r : ℝ) : ball (S.symm c') r ≃ₜ ball c' (S.ratio * r) :=
  S.toHomeomorph.subtype (fun x => by
    change x ∈ ball (S.symm c') r ↔ S x ∈ ball c' (S.ratio * r)
    rw [← S.mem_ball_apply (x := S.symm c') (y := x) (r := r), S.apply_symm_apply])

@[simp] theorem ballHomeomorph'_val (c' : E) (r : ℝ) (x : ball (S.symm c') r) :
    (S.ballHomeomorph' c' r x).val = S x.val := rfl

end MetricSimilarity

/-- The same spins at the positions moved by the metric similarity. -/
def moveSystem (H : AmbientSpinSystem.{u,v} E) (S : MetricSimilarity E) : AmbientSpinSystem.{u,v} E where
  Site := H.Site
  dim := H.dim
  dim_pos := H.dim_pos
  position i := S (H.position i)
  finite_on_compact K h :=
    H.finite_on_compact (S ⁻¹' K) (S.toHomeomorph.isCompact_preimage.mpr h)

end Metric

section Euclidean
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A positive Euclidean similarity as a metric similarity. -/
def Similarity.toMetric (T : Similarity V) : MetricSimilarity V where
  toFun := T
  invFun := T.symm
  left_inv := T.symm_apply_apply
  right_inv := T.apply_symm_apply
  ratio := T.ratio
  ratio_pos := T.ratio_pos
  dist_map := T.dist_apply

@[simp] theorem Similarity.toMetric_ratio (T : Similarity V) : T.toMetric.ratio = T.ratio := rfl

/-- A linear isometry as a metric similarity of ratio one, with the
isometry itself as point map. -/
def MetricSimilarity.ofLinearIsometry (e : V ≃ₗᵢ[ℝ] V) : MetricSimilarity V where
  toFun x := e x
  invFun x := e.symm x
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  ratio := 1
  ratio_pos := one_pos
  dist_map x y := by rw [e.dist_map, one_mul]

@[simp] theorem MetricSimilarity.ofLinearIsometry_ratio (e : V ≃ₗᵢ[ℝ] V) :
    (MetricSimilarity.ofLinearIsometry e).ratio = 1 := rfl

/-- The system moved by a Euclidean similarity is the system moved by the
underlying metric similarity. -/
theorem similarSystem_eq_moveSystem (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) :
    similarSystem H T = moveSystem H T.toMetric := rfl

end Euclidean

section Similar
variable {V : Type u} [MetricSpace V]
variable {H : AmbientSpinSystem.{u,v} V} {T : MetricSimilarity V} {Q : Type w} [TopologicalSpace Q]

/-- The two sources have the same source space, and their physical maps
differ by the similarity. -/
structure SimilarSource (T : MetricSimilarity V) (s : Source H Q) (s' : Source (moveSystem H T) Q) :
    Prop where
  map_eq : ∀ x, s'.map x = T (s.map x)

/-- A source pushed forward to the moved system. -/
def pushSource (s : Source H Q) (T : MetricSimilarity V) : Source (moveSystem H T) Q where
  map x := T (s.map x)
  continuous_map := T.continuous.comp s.continuous_map
  locally_injective x := by
    obtain ⟨U, hU, hx, hi⟩ := s.locally_injective x
    exact ⟨U, hU, hx, T.injective.comp_injOn hi⟩

/-- A source of the moved system pulled back to the original system. -/
def pullSource (s' : Source (moveSystem H T) Q) : Source H Q where
  map x := T.symm (s'.map x)
  continuous_map := T.symm.continuous.comp s'.continuous_map
  locally_injective x := by
    obtain ⟨U, hU, hx, hi⟩ := s'.locally_injective x
    exact ⟨U, hU, hx, T.symm.injective.comp_injOn hi⟩

theorem similarSource_pushSource (s : Source H Q) (T : MetricSimilarity V) :
    SimilarSource T s (pushSource s T) := ⟨fun _ => rfl⟩

theorem similarSource_pullSource (s' : Source (moveSystem H T) Q) :
    SimilarSource T (pullSource s') s' := ⟨fun x => (T.apply_symm_apply (s'.map x)).symm⟩

@[simp] theorem pullSource_map (s' : Source (moveSystem H T) Q) (x : Q) :
    (pullSource s').map x = T.symm (s'.map x) := rfl

namespace SimilarSource
variable {s : Source H Q} {s' : Source (moveSystem H T) Q} (hs : SimilarSource T s s')
include hs

theorem image_eq (A : Set Q) : s'.map '' A = T '' (s.map '' A) := by
  rw [image_image]
  exact image_congr fun x _ => hs.map_eq x

theorem injOn_iff {A : Set Q} : InjOn s'.map A ↔ InjOn s.map A := by
  constructor
  · intro h x hx y hy e
    exact h hx hy (by rw [hs.map_eq, hs.map_eq, e])
  · intro h x hx y hy e
    rw [hs.map_eq, hs.map_eq] at e
    exact h hx hy (T.injective e)

/-- The same occurrence, as an occurrence of the moved source. -/
def occ (i : s.Occurrence) : s'.Occurrence :=
  ⟨i.val, (hs.map_eq i.val.2).trans (congrArg T i.property)⟩

/-- The same occurrence, as an occurrence of the original source. -/
def occInv (j : s'.Occurrence) : s.Occurrence :=
  ⟨j.val, T.injective ((hs.map_eq j.val.2).symm.trans j.property)⟩

/-- A ball section of the original source as a section of the moved source
over the image ball. -/
def pushSection {c : V} {r : ℝ} (β : BallSection s c r) : BallSection s' (T c) (T.ratio * r) where
  «section» y := β.section (T.ballHomeomorph c r y)
  isOpenEmbedding_section := β.isOpenEmbedding_section.comp (T.ballHomeomorph c r).isOpenEmbedding
  right_inverse y := by
    rw [hs.map_eq, β.right_inverse]
    exact T.apply_symm_apply y.val

theorem pushSection_patch {c : V} {r : ℝ} (β : BallSection s c r) :
    (hs.pushSection β).patch = β.patch :=
  (T.ballHomeomorph c r).surjective.range_comp β.section

/-- A ball section of the moved source as a section of the original source
over the preimage ball. -/
def pullSection {c' : V} {r : ℝ} (β' : BallSection s' c' (T.ratio * r)) :
    BallSection s (T.symm c') r where
  «section» x := β'.section (T.ballHomeomorph' c' r x)
  isOpenEmbedding_section := β'.isOpenEmbedding_section.comp (T.ballHomeomorph' c' r).isOpenEmbedding
  right_inverse x := by
    apply T.injective
    rw [← hs.map_eq, β'.right_inverse]
    rfl

theorem pullSection_patch {c' : V} {r : ℝ} (β' : BallSection s' c' (T.ratio * r)) :
    (hs.pullSection β').patch = β'.patch :=
  (T.ballHomeomorph' c' r).surjective.range_comp β'.section

/-- Branch patches of radius `c*r` of the moved source are exactly the
branch patches of radius `r` of the original source. -/
theorem isBranchPatch_iff {r : ℝ} {P : Set Q} :
    IsBranchPatch s' (T.ratio * r) P ↔ IsBranchPatch s r P := by
  constructor
  · rintro ⟨c', β', rfl⟩
    exact ⟨T.symm c', hs.pullSection β', hs.pullSection_patch β'⟩
  · rintro ⟨c, β, rfl⟩
    exact ⟨T c, hs.pushSection β, hs.pushSection_patch β⟩

variable [CompactSpace Q]

/-- The occurrences in a source region are the same for the two sources. -/
def occEquiv (A : Set Q) : s.regionSites A ≃ s'.regionSites A where
  toFun i := ⟨hs.occ i.val, (s'.mem_regionSites A _).mpr ((s.mem_regionSites A _).mp i.property)⟩
  invFun j := ⟨hs.occInv j.val, (s.mem_regionSites A _).mpr ((s'.mem_regionSites A _).mp j.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabeling of the tensor basis of a source region. Every spin keeps
its own basis; only the proof that it is an occurrence changes. -/
def basisEquiv (A : Set Q) : s.RegionBasis A ≃ s'.RegionBasis A :=
  relabelBasis (hs.occEquiv A) (fun i => Equiv.refl (s.localBasis i.val))

theorem basisEquiv_symm_apply (A : Set Q) (ψ : s'.RegionBasis A) (i : s.regionSites A) :
    (hs.basisEquiv A).symm ψ i = ψ (hs.occEquiv A i) := rfl

/-- The relabeling of states of a source region to the moved source. -/
def toSimilar (A : Set Q) : QChannel (s.RegionBasis A) (s'.RegionBasis A) :=
  QChannel.reindex (hs.basisEquiv A)

/-- The relabeling of states of a source region to the original source. -/
def fromSimilar (A : Set Q) : QChannel (s'.RegionBasis A) (s.RegionBasis A) :=
  QChannel.reindex (hs.basisEquiv A).symm

@[simp] theorem fromSimilar_toSimilar (A : Set Q) (ρ : s.RegionState A) :
    (hs.fromSimilar A).mapState ((hs.toSimilar A).mapState ρ) = ρ :=
  QState.ext (reindex_inverse_apply (hs.basisEquiv A).symm ρ.val)

@[simp] theorem toSimilar_fromSimilar (A : Set Q) (ρ : s'.RegionState A) :
    (hs.toSimilar A).mapState ((hs.fromSimilar A).mapState ρ) = ρ :=
  QState.ext (reindex_inverse_apply (hs.basisEquiv A) ρ.val)

theorem toSimilar_injective (A : Set Q) : Function.Injective (hs.toSimilar A).mapState :=
  Function.LeftInverse.injective (hs.fromSimilar_toSimilar A)

theorem occEquiv_mem_iff (A W : Set Q) (i : s.regionSites W) :
    i.val ∈ s.regionSites A ↔ (hs.occEquiv W i).val ∈ s'.regionSites A := by
  rw [s.mem_regionSites, s'.mem_regionSites]
  rfl

theorem basisEquiv_eq_subsetBasisEquiv {A W : Set Q} (hAW : A ⊆ W) :
    hs.basisEquiv A = subsetBasisEquiv (hs.occEquiv W) (fun i => Equiv.refl (s.localBasis i.val))
      (s.regionSites_mono hAW) (s'.regionSites_mono hAW) (hs.occEquiv_mem_iff A W) := rfl

/-- Partial traces between nested source regions commute with the
relabeling, on all operators. -/
theorem restriction_toSimilar_operator {A W : Set Q} (hAW : A ⊆ W) (X : Operator (s.RegionBasis W)) :
    (s'.restriction hAW).toLinearMap ((hs.toSimilar W).toLinearMap X) =
      (hs.toSimilar A).toLinearMap ((s.restriction hAW).toLinearMap X) := by
  have hh := restriction_relabel (H := s.localBasis) (H' := s'.localBasis) (hs.occEquiv W)
    (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hAW) (s'.regionSites_mono hAW)
    (hs.occEquiv_mem_iff A W) X
  rw [← hs.basisEquiv_eq_subsetBasisEquiv hAW] at hh
  exact hh

/-- Partial traces between nested source regions commute with the relabeling. -/
theorem restriction_toSimilar {A W : Set Q} (hAW : A ⊆ W) (ρ : s.RegionState W) :
    (s'.restriction hAW).mapState ((hs.toSimilar W).mapState ρ) =
      (hs.toSimilar A).mapState ((s.restriction hAW).mapState ρ) :=
  QState.ext (hs.restriction_toSimilar_operator hAW ρ.val)

variable [ProperSpace V] (σ : GlobalState H.siteBasis)

omit [CompactSpace Q] in
/-- The physical sites of an embedded source set are the same site labels
for the two systems. -/
theorem regionSites_image (A : Set Q) (hb : Bornology.IsBounded (s.map '' A))
    (hb' : Bornology.IsBounded (s'.map '' A)) :
    (moveSystem H T).regionSites (s'.map '' A) hb' = H.regionSites (s.map '' A) hb := by
  ext i
  refine ((moveSystem H T).mem_regionSites _ _ i).trans (Iff.trans ?_ (H.mem_regionSites _ _ i).symm)
  rw [hs.image_eq]
  exact T.injective.mem_set_image

/-- **The embedded reference of the global state is carried to itself.**
On a source set embedded by the physical maps, the reference of the one
global state for the moved system is the relabeled reference for the
original system. -/
theorem fromSimilar_embeddedReference {A : Set Q} (hi : InjOn s.map A) (hi' : InjOn s'.map A) :
    (hs.fromSimilar A).mapState (embeddedReference s' σ hi') = embeddedReference s σ hi := by
  have hb := (isCompact_range s.continuous_map).isBounded.subset (image_subset_range s.map A)
  have hb' := (isCompact_range s'.continuous_map).isBounded.subset (image_subset_range s'.map A)
  change (QChannel.reindex (hs.basisEquiv A).symm).mapState
      ((QChannel.reindex (FiniteEmbeddedWitness.basisEquiv s' hi' hb').symm).mapState
        (σ.state ((moveSystem H T).regionSites (s'.map '' A) hb'))) =
    (QChannel.reindex (FiniteEmbeddedWitness.basisEquiv s hi hb).symm).mapState
      (σ.state (H.regionSites (s.map '' A) hb))
  rw [← reindex_trans_state]
  refine reindex_state_congr σ (hs.regionSites_image A hb hb')
    ((FiniteEmbeddedWitness.basisEquiv s' hi' hb').symm.trans (hs.basisEquiv A).symm)
    (FiniteEmbeddedWitness.basisEquiv s hi hb).symm ?_
  intro ψ
  funext i
  rw [FiniteEmbeddedWitness.basisEquiv_symm_apply, Equiv.trans_apply, hs.basisEquiv_symm_apply]
  exact Eq.trans (FiniteEmbeddedWitness.basisEquiv_symm_apply s' hi' hb' _ (hs.occEquiv A i)) rfl

theorem toSimilar_embeddedReference {A : Set Q} (hi : InjOn s.map A) (hi' : InjOn s'.map A) :
    (hs.toSimilar A).mapState (embeddedReference s σ hi) = embeddedReference s' σ hi' := by
  rw [← hs.fromSimilar_embeddedReference σ hi hi', hs.toSimilar_fromSimilar]

/-- Consistency with the global references at radius `c*r` for the moved
source is consistency at radius `r` for the original source. The data radii
are arbitrary admissible ones. -/
theorem isConsistentOn_toSimilar_iff {R R' r : ℝ} (hr : r ≤ R) (hr' : T.ratio * r ≤ R')
    {W : Set Q} (η : s.RegionState W) :
    IsConsistentOn s' (BallDataOn.ofGlobalState (H := moveSystem H T) (U := univ) (R := R') σ) W
        (T.ratio * r) hr' ((hs.toSimilar W).mapState η) ↔
      IsConsistentOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) W r hr η := by
  rw [isConsistentOn_ofGlobalState_iff s σ hr η]
  rw [isConsistentOn_ofGlobalState_iff (H := moveSystem H T) s' σ hr' ((hs.toSimilar W).mapState η)]
  constructor
  · intro h P hPW hi hP
    have h' := h P hPW (hs.injOn_iff.mpr hi) (hs.isBranchPatch_iff.mpr hP)
    rw [hs.restriction_toSimilar, ← hs.toSimilar_embeddedReference σ hi (hs.injOn_iff.mpr hi)] at h'
    exact hs.toSimilar_injective P h'
  · intro h P hPW hi' hP'
    have h' := h P hPW (hs.injOn_iff.mp hi') (hs.isBranchPatch_iff.mp hP')
    rw [hs.restriction_toSimilar, h']
    exact hs.toSimilar_embeddedReference σ _ hi'

/-- **Scale covariance of the information convex set.** A state of a source
region lies in the information convex set of the global reference at radius
`r` exactly when its relabeling lies in that of the moved source at radius
`c*r`. Witness region and visible region are the same source sets. -/
theorem toSimilar_mem_informationConvexOn_iff {R R' r : ℝ} (hr : r ≤ R) (hr' : T.ratio * r ≤ R')
    {A W : Set Q} (hAW : A ⊆ W) (ρ : s.RegionState A) :
    (hs.toSimilar A).mapState ρ ∈ informationConvexOn s'
        (BallDataOn.ofGlobalState (H := moveSystem H T) (U := univ) (R := R') σ) A W hAW
        (T.ratio * r) hr' ↔
      ρ ∈ informationConvexOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) A W hAW r hr := by
  constructor
  · rintro ⟨η', hη', e⟩
    refine ⟨(hs.fromSimilar W).mapState η', ?_, ?_⟩
    · apply (hs.isConsistentOn_toSimilar_iff σ hr hr' _).mp
      rw [hs.toSimilar_fromSimilar]
      exact hη'
    · apply hs.toSimilar_injective A
      have h1 := hs.restriction_toSimilar hAW ((hs.fromSimilar W).mapState η')
      rw [hs.toSimilar_fromSimilar] at h1
      exact h1.symm.trans e
  · rintro ⟨η, hη, e⟩
    refine ⟨(hs.toSimilar W).mapState η, (hs.isConsistentOn_toSimilar_iff σ hr hr' η).mpr hη, ?_⟩
    change (s'.restriction hAW).mapState ((hs.toSimilar W).mapState η) = _
    rw [hs.restriction_toSimilar]
    exact congrArg (hs.toSimilar A).mapState e

/-- The physical marginal equation on an embedded source set is the same
for the two systems. -/
theorem toSimilar_physical_marginal_iff {A : Set Q} (hi : InjOn s.map A) (hi' : InjOn s'.map A)
    (hb : Bornology.IsBounded (s.map '' A)) (hb' : Bornology.IsBounded (s'.map '' A))
    (ρ : s.RegionState A) :
    (toPhysical s' hi' hb').mapState ((hs.toSimilar A).mapState ρ) =
        σ.state ((moveSystem H T).regionSites (s'.map '' A) hb') ↔
      (toPhysical s hi hb).mapState ρ = σ.state (H.regionSites (s.map '' A) hb) := by
  rw [physical_marginal_iff_embedded s σ hi hb ρ]
  rw [physical_marginal_iff_embedded (H := moveSystem H T) s' σ hi' hb' ((hs.toSimilar A).mapState ρ)]
  rw [← hs.toSimilar_embeddedReference σ hi hi']
  exact (hs.toSimilar_injective A).eq_iff

/-- **Scale covariance of the host statement.** A state in the information
convex set of the global reference whose marginal on an embedded marked
set is the global one exists for the moved source at reference radius
`c*r` if and only if it exists for the original source at radius `r`. -/
theorem vacuum_iff {R R' r : ℝ} (hr : r ≤ R) (hr' : T.ratio * r ≤ R') {K A W : Set Q}
    (hKA : K ⊆ A) (hAW : A ⊆ W) (hi : InjOn s.map K) (hi' : InjOn s'.map K)
    (hb : Bornology.IsBounded (s.map '' K)) (hb' : Bornology.IsBounded (s'.map '' K)) :
    (∃ τ' : s'.RegionState A,
        τ' ∈ informationConvexOn s'
          (BallDataOn.ofGlobalState (H := moveSystem H T) (U := univ) (R := R') σ) A W hAW
          (T.ratio * r) hr' ∧
        (toPhysical s' hi' hb').mapState ((s'.restriction hKA).mapState τ') =
          σ.state ((moveSystem H T).regionSites (s'.map '' K) hb')) ↔
      ∃ τ : s.RegionState A,
        τ ∈ informationConvexOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) A W hAW r hr ∧
        (toPhysical s hi hb).mapState ((s.restriction hKA).mapState τ) =
          σ.state (H.regionSites (s.map '' K) hb) := by
  constructor
  · rintro ⟨τ', hτ', vac⟩
    refine ⟨(hs.fromSimilar A).mapState τ', ?_, ?_⟩
    · apply (hs.toSimilar_mem_informationConvexOn_iff σ hr hr' hAW _).mp
      rw [hs.toSimilar_fromSimilar]
      exact hτ'
    · apply (hs.toSimilar_physical_marginal_iff σ hi hi' hb hb' _).mp
      have h1 := hs.restriction_toSimilar hKA ((hs.fromSimilar A).mapState τ')
      rw [hs.toSimilar_fromSimilar] at h1
      rw [← h1]
      exact vac
  · rintro ⟨τ, hτ, vac⟩
    refine ⟨(hs.toSimilar A).mapState τ,
      (hs.toSimilar_mem_informationConvexOn_iff σ hr hr' hAW τ).mpr hτ, ?_⟩
    rw [hs.restriction_toSimilar]
    exact (hs.toSimilar_physical_marginal_iff σ hi hi' hb hb' _).mpr vac

/-- **Scale covariance with a family of marked sets.** A state in the
information convex set whose marginals on a family of embedded marked sets
are the embedded references of the global state exists for the moved source
at reference radius `r' = c*r` exactly when one exists for the original
source at radius `r`. -/
theorem embedded_sector_iff {ι : Type*} {R R' r r' : ℝ} (hrr : r' = T.ratio * r) (hr : r ≤ R)
    (hr' : r' ≤ R') {A W : Set Q} (hAW : A ⊆ W) (K : ι → Set Q) (hKA : ∀ i, K i ⊆ A)
    (hi : ∀ i, InjOn s.map (K i)) (hi' : ∀ i, InjOn s'.map (K i)) :
    (∃ τ' : s'.RegionState A,
        τ' ∈ informationConvexOn s'
          (BallDataOn.ofGlobalState (H := moveSystem H T) (U := univ) (R := R') σ) A W hAW r' hr' ∧
        ∀ i, (s'.restriction (hKA i)).mapState τ' = embeddedReference s' σ (hi' i)) ↔
      ∃ τ : s.RegionState A,
        τ ∈ informationConvexOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) A W hAW r hr ∧
        ∀ i, (s.restriction (hKA i)).mapState τ = embeddedReference s σ (hi i) := by
  subst hrr
  constructor
  · rintro ⟨τ', hτ', hm⟩
    refine ⟨(hs.fromSimilar A).mapState τ', ?_, fun i => ?_⟩
    · apply (hs.toSimilar_mem_informationConvexOn_iff σ hr hr' hAW _).mp
      rw [hs.toSimilar_fromSimilar]
      exact hτ'
    · apply hs.toSimilar_injective (K i)
      have h1 := hs.restriction_toSimilar (hKA i) ((hs.fromSimilar A).mapState τ')
      rw [hs.toSimilar_fromSimilar] at h1
      rw [← h1, hs.toSimilar_embeddedReference σ (hi i) (hi' i)]
      exact hm i
  · rintro ⟨τ, hτ, hm⟩
    refine ⟨(hs.toSimilar A).mapState τ,
      (hs.toSimilar_mem_informationConvexOn_iff σ hr hr' hAW τ).mpr hτ, fun i => ?_⟩
    rw [hs.restriction_toSimilar, hm i]
    exact hs.toSimilar_embeddedReference σ (hi i) (hi' i)

/-- The host statement with the scaled reference radius named separately. -/
theorem vacuum_iff_of_eq {R R' r r' : ℝ} (hrr : r' = T.ratio * r) (hr : r ≤ R) (hr' : r' ≤ R')
    {K A W : Set Q} (hKA : K ⊆ A) (hAW : A ⊆ W) (hi : InjOn s.map K) (hi' : InjOn s'.map K)
    (hb : Bornology.IsBounded (s.map '' K)) (hb' : Bornology.IsBounded (s'.map '' K)) :
    (∃ τ' : s'.RegionState A,
        τ' ∈ informationConvexOn s'
          (BallDataOn.ofGlobalState (H := moveSystem H T) (U := univ) (R := R') σ) A W hAW r' hr' ∧
        (toPhysical s' hi' hb').mapState ((s'.restriction hKA).mapState τ') =
          σ.state ((moveSystem H T).regionSites (s'.map '' K) hb')) ↔
      ∃ τ : s.RegionState A,
        τ ∈ informationConvexOn s (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R) σ) A W hAW r hr ∧
        (toPhysical s hi hb).mapState ((s.restriction hKA).mapState τ) =
          σ.state (H.regionSites (s.map '' K) hb) := by
  subst hrr
  exact hs.vacuum_iff σ hr hr' hKA hAW hi hi' hb hb'

end SimilarSource
end Similar

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.reindex_state_congr,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.image_patch,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.reference_ofGlobalState_eq_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.isConsistentOn_ofGlobalState_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_marginal_iff_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.embedding_injOn_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.toTarget_embeddedReference,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.embedding_sector_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.embedded_sector_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.pushSource,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.pullSource,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSource_pushSource,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSource_pullSource,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.symm,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.trans,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.toHomeomorph,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.ballHomeomorph,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.ballHomeomorph',
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.MetricSimilarity.ofLinearIsometry,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.moveSystem,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.toMetric,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSystem_eq_moveSystem,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.injOn_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.pushSection,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.pushSection_patch,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.pullSection,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.pullSection_patch,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.isBranchPatch_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.occEquiv,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.basisEquiv,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.fromSimilar_toSimilar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.toSimilar_fromSimilar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.restriction_toSimilar_operator,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.restriction_toSimilar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.regionSites_image,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.fromSimilar_embeddedReference,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.toSimilar_embeddedReference,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.isConsistentOn_toSimilar_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.toSimilar_mem_informationConvexOn_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.toSimilar_physical_marginal_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.vacuum_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.SimilarSource.vacuum_iff_of_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
