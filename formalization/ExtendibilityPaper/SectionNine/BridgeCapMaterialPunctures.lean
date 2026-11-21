import ExtendibilityPaper.SectionNine.BridgeCapMaterialSheets

/-! Recover the two holes and their labels on the original bridge, using the
physical annular shells and the material tube coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

def StandardAttachment.hole (S : StandardAttachment F G c) (i : Bool) : Set (ℝ × Ambient m) :=
  S.placement i '' closedBall 0 (1/2)

theorem StandardAttachment.compact_hole (S : StandardAttachment F G c) (i : Bool) :
    IsCompact (S.hole i) :=
  (isCompact_closedBall _ _).image (S.placement i).continuous

namespace MaterialSheets
variable (L : MaterialSheets S f)

def capped : Set (ℝ × Ambient m) := L.occupied ∪ (S.hole false ∪ S.hole true)

theorem compact_capped [NeZero m] [CompactSpace M] : IsCompact L.capped := by
  obtain ⟨h,sm,_,_,im,_,_⟩ := L.realize
  exact (im ▸ isCompact_range sm.continuous).union ((S.compact_hole false).union (S.compact_hole true))

/-- The original outer label, followed in the material chart, fills precisely
the boundary of the cap that will be removed. -/
theorem labeled_frontier {Y : Type*} (a : Y → M) (i : Bool)
    (onCap : ∀ n, a n∈L.cap i) (face : range (f.map ∘ a)=frontier (F i).image)
    {h : M → ℝ × Ambient m} (onSheet : ∀ x∈L.cap i, h x=S.annulus i (f.map x)) :
    range (h ∘ a)=frontier (S.hole i) := by
  have eq : h ∘ a=(S.annulus i) ∘ (f.map ∘ a) := funext fun n => onSheet _ (onCap n)
  rw [eq,range_comp,face]
  exact S.outer_label i

/-- Filling the two outer boundary components is reversed by removing the
open caps, even if the two physical fillings overlap. -/
theorem puncture_capped [NeZero m] {Y : Type*} (a : Bool → Y → M)
    (onCap : ∀ i n, a i n∈L.cap i)
    (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image)
    (pieces : ∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) :
    L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied := by
  obtain ⟨h,_,_,_,im,onSheet,onTube⟩ := L.realize
  have boundary (i : Bool) : frontier (S.hole i) ⊆ L.occupied := by
    rw [←L.labeled_frontier (a i) i (onCap i) (face i) (onSheet i),←im]
    rintro _ ⟨n,rfl⟩
    exact mem_range_self (a i n)
  have capOpen (i : Bool) : S.hole i ⊆ S.capOpen i :=
    (image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1))).trans (S.filled_cap_inside i)
  have distinct {i j : Bool} (ne : i≠j) : Disjoint (S.capOpen i) (S.capOpen j) := by
    cases i <;> cases j <;> first | exact (ne rfl).elim | exact S.cap_disjoint | exact S.cap_disjoint.symm
  have avoid (x : M) (j : Bool) : h x∉interior (S.hole j) := by
    intro hit
    rcases pieces x with ⟨i,hi,hs⟩|ht
    · rw [onSheet i x hi] at hit
      by_cases same : i=j
      · subst j
        have shell := mem_image_of_mem (S.annulus i) hs
        rw [S.shell_image] at shell
        exact shell.2 hit
      · exact (Set.disjoint_left.mp (distinct same)) (L.cap_domain i hi) (capOpen j (interior_subset hit))
    · have far := (S.holes_away j (interior_subset hit)).1
      rw [onTube x ht] at far
      exact (not_lt_of_ge far.le) (S.tube_band _ (L.tube_domain ht).2)
  apply Subset.antisymm
  · rintro z ⟨hz,out⟩
    rcases hz with here|left|right
    · exact here
    · exact boundary false ⟨subset_closure left,fun hit => out (Or.inl hit)⟩
    · exact boundary true ⟨subset_closure right,fun hit => out (Or.inr hit)⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := im.symm ▸ hz
    exact ⟨Or.inl hz,fun hit => hit.elim (avoid x false) (avoid x true)⟩

end MaterialSheets
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
