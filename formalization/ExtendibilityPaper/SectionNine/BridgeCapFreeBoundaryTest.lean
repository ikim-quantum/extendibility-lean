import ExtendibilityPaper.SectionNine.BridgeMaterialBoundaryFrontier
import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleEndpoint
import ExtendibilityPaper.SectionNine.FilledDiskExteriorCollar

/-! A capped material attachment is determined by its free source boundary.
The test is pointwise on the original material charts and needs neither an
occupied-set equality nor a parametrization of the free component. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ} [NeZero m]
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R} {F G : Bool → SmoothDiskEmbedding (m+1)}
  {patch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {S : StandardAttachment F G patch} {L : MaterialSheets S p.f}

/-- Testing just the unmarked free-boundary points against a candidate
disk sphere identifies the entire capped material in the auxiliary chart. -/
theorem capped_body_of_free_face (E : MaterialBoundaryLabels L) (Z : V ≃ₘ[ℝ] P)
    (cap : ∀ n, n∉range (E.label false) ∪ range (E.label true) →
      ∀ i, b.inclusion n ∈ L.cap i → S.annulus i (p.f.boundaryMap n) ∈ Z '' sphere 0 1)
    (tube : ∀ n, n∉range (E.label false) ∪ range (E.label true) →
      b.inclusion n ∈ L.tube → S.tubeChart (L.coord (b.inclusion n)) ∈ Z '' sphere 0 1) :
    Z '' closedBall 0 1=L.capped := by
  obtain ⟨h,sm,reg,inj,im,onCap,onTube⟩ := L.realize
  let g := Z.symm ∘ h
  have sg : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ g := Z.symm.contMDiff.comp sm
  let k : ImmersedRegion (m+1) M N := {
    boundary := b
    map := ⟨g,sg⟩
    differential_injective x := by
      have undo : Z ∘ g=h := funext (fun y => Z.apply_symm_apply (h y))
      have eq := mfderiv_comp x (Z.contMDiff.mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp))
      rw [undo] at eq
      intro v w same
      apply reg x
      rw [eq]
      exact congrArg (mfderiv (𝓡 (m+1)) 𝓘(ℝ,P) Z (g x)) same }
  let e := Z.toHomeomorph
  have fo : range (h ∘ b.inclusion)=frontier L.occupied := by
    have mat := material_boundary_frontier p k (Z.symm.injective.comp inj)
    change range ((Z.symm ∘ h) ∘ b.inclusion)=frontier (range (Z.symm ∘ h)) at mat
    have a : range ((Z.symm ∘ h) ∘ b.inclusion)=e.symm '' range (h ∘ b.inclusion) := range_comp e.symm (h ∘ b.inclusion)
    have a' : range (Z.symm ∘ h)=e.symm '' L.occupied := (range_comp ..).trans (congrArg _ im)
    rw [a,a',←e.symm.image_frontier] at mat
    exact e.symm.injective.image_injective mat
  have incl : frontier L.capped ⊆ Z '' sphere 0 1 := by
    intro x hx
    have present := L.compact_capped.isClosed.frontier_subset hx
    have no (i : Bool) : x∉S.hole i := fun hi => hx.2 (E.hole_subset_interior_capped i hi)
    have occ : x∈L.occupied := present.elim id (fun h => (h.elim (no false) (no true)).elim)
    have edge : x∈frontier L.occupied := ⟨subset_closure occ,fun inside => hx.2
      (interior_mono (show L.occupied⊆L.capped from subset_union_left) inside)⟩
    obtain ⟨n,rfl⟩ := fo.symm ▸ edge
    have free : n∉range (E.label false) ∪ range (E.label true) := by
      have avoid (i : Bool) : n∉range (E.label i) := by
        rintro ⟨z,hz⟩
        have base := L.labeled_frontier (b.inclusion ∘ E.label i) i (E.on_cap i) (E.face_map i) (onCap i)
        have hit : h (b.inclusion (E.label i z)) ∈ frontier (S.hole i) :=
          base ▸ mem_range_self (f:=h ∘ (b.inclusion ∘ E.label i)) z
        exact no i ((S.compact_hole i).isClosed.frontier_subset (hz ▸ hit))
      exact fun hu => hu.elim (avoid false) (avoid true)
    rcases L.cover (b.inclusion n) with ⟨i,hi⟩|ht
    · change h (b.inclusion n)∈_
      rw [onCap i _ hi]
      have eq : p.f.map (b.inclusion n)=p.f.boundaryMap n := by
        change _=p.f.map (p.f.boundary.inclusion n); rw [p.boundary_eq]
      rw [eq]
      exact cap n free i hi
    · change h (b.inclusion n)∈_
      rw [onTube _ ht]
      exact tube n free ht
  have hc := L.compact_capped.image e.symm.continuous
  have inner : (interior L.capped).Nonempty := ⟨_,E.hole_subset_interior_capped false
    (mem_image_of_mem (S.placement false) (mem_closedBall_self (by norm_num : (0:ℝ)≤1/2)))⟩
  have eq := FilledDiskExterior.compact_body_of_round_frontier (c:=(0:V)) zero_lt_one hc
    (e.symm.image_interior L.capped ▸ inner.image e.symm) (by
      rw [←e.symm.image_frontier]
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := incl hy
      simpa [e] using hz)
  apply e.symm.injective.image_injective
  change e.symm '' (e '' closedBall 0 1)=e.symm '' L.capped
  rw [eq,←image_comp]; simp

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.capped_body_of_free_face
