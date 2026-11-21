import ExtendibilityPaper.SectionNine.BridgeMarkedOuterFaces
import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleEndpoint
import ExtendibilityPaper.SectionNine.SeparatedBalls

/-! # Recognizing the source of a capped bridge from its two original annuli -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R}

/-- The tube meets both connected annuli, so their closed or open faces
and any tangencies at the two attachments do not affect connectedness. -/
theorem preconnected_marked_bridge (a : Bool → MarkedAnnularEnd p.f) {T : Set M}
    (neck : IsPreconnected T) (join : ∀ i, (T∩(a i).source).Nonempty)
    (cover : ∀ x, x∈(a false).source ∨ x∈(a true).source ∨ x∈T) : PreconnectedSpace M := by
  have dim : 1 < Module.rank ℝ (Ambient (m+1)) := Module.one_lt_rank_of_one_lt_finrank
    (by have := NeZero.pos m; simpa [Ambient] using (show 1 < m+1 by omega))
  letI : PreconnectedSpace (RoundBall.Boundary (m+1)) := isPreconnected_iff_preconnectedSpace.mp
    (isPathConnected_sphere dim 0 zero_le_one).isConnected.isPreconnected
  have one (i) : IsPreconnected (a i).source := isPreconnected_range (a i).mark.continuous
  have first := IsPreconnected.union' (join false) neck (one false)
  have hit : ((T∪(a false).source)∩(a true).source).Nonempty := by
    obtain ⟨x,ht,ha⟩ := join true
    exact ⟨x,Or.inl ht,ha⟩
  apply preconnectedSpace_iff_univ.mpr
  have all : (T∪(a false).source)∪(a true).source=univ := eq_univ_of_forall fun x =>
    (cover x).elim (fun h => Or.inl (Or.inr h)) (fun h => h.elim Or.inr (fun t => Or.inl (Or.inl t)))
  rw [←all]
  exact IsPreconnected.union' hit first (one true)

variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c} {L : MaterialSheets S p.f}

/-- A disk realization of the capped material supplies the endpoint for
Lemma 9.4 with its actual marked ends. The markings, inward collars,
interior locations of the cap disks, and puncture identity are all derived. -/
theorem intrinsic_disk_endpoint_of_annuli (a : Bool → MarkedAnnularEnd p.f) {T : Set M}
    (closed : IsClosed T) (neck : IsPreconnected T)
    (join : ∀ i, (T∩(a i).source).Nonempty)
    (apart : Disjoint (a false).source (a true).source)
    (cover : ∀ x, x∈(a false).source ∨ x∈(a true).source ∨ x∈T)
    (seam : ∀ i x, x∈(a i).source∩T → ∃ n, x=(a i).mark (n,0))
    (ball : ∀ i, (a i).outer=F i) (sheet : ∀ i, (a i).outerSource⊆L.cap i)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=L.capped) :
    ∃ E : IntrinsicDiskEndpoint L, ∀ i, range (E.label i)=b.inclusion ⁻¹' (a i).outerSource := by
  letI : T2Space N := b.embedding.t2Space
  letI : PreconnectedSpace M := preconnected_marked_bridge a neck join cover
  have disj (i : Bool) : Disjoint (a i).source (a (!i)).source := by cases i; exact apart; exact apart.symm
  have covers (i : Bool) (x : M) : x∈(a i).source ∨ x∈(a (!i)).source ∨ x∈T := by
    cases i
    · exact cover x
    · rcases cover x with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have near i := outer_face_in_source_interior (a i) (a (!i)) closed (disj i) (covers i) (seam i)
  choose j op mark face inj inward using fun i => (a i).exposed_boundary_label p (near i)
  let labels : MaterialBoundaryLabels L := {
    label := j
    continuous := fun i => (op i).continuous
    open_range := fun i => (op i).isOpen_range
    on_cap := fun i n => sheet i ⟨n,(mark i n).symm⟩
    face := fun i => ball i ▸ face i
    embedded := inj
    inward := fun i => ball i ▸ inward i }
  refine ⟨IntrinsicDiskEndpoint.ofConnected labels disk,?_⟩
  intro i
  change range (j i)=b.inclusion ⁻¹' (a i).outerSource
  have mat : b.inclusion '' range (j i)=(a i).outerSource := by
    rw [←range_comp]
    exact congrArg range (funext (mark i))
  rw [←mat,preimage_image_eq _ b.embedding.injective]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.intrinsic_disk_endpoint_of_annuli
