import ExtendibilityPaper.SectionNine.MergingMaterialCollarGlued
import ExtendibilityPaper.SectionNine.MergingMaterialCollarWindows
import ExtendibilityPaper.SectionNine.MergingInnerCapFacePair

/-! Assemble the single material quotient with both rounded attachment
windows, preserving distinct occurrences on the physical overlaps away
from the designated seams. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.StandardMerging
namespace MaterialCollar
variable {E : Type*} [NormedAddCommGroup E]
variable {T : Set E} {A K W R : Bool → Set E} {r : ℝ}

/-- Two separated attaching windows can use a single tube sheet. -/
theorem Overlap.join (H : ∀ i, Overlap T (A i) (K i) (W i) (R i) r)
    (distinct : ∀ i j, i≠j → Disjoint (W i) (A j ∪ W j)) :
    Overlap T (⋃ i,A i) (⋃ i,K i) (⋃ i,W i) (⋃ i,R i ∩ W i) r := by
  have same {i j x} (hx : x∈W i) (hy : x∈A j ∪ W j) : i=j := by
    by_contra ne
    exact disjoint_left.mp (distinct i j ne) hx hy
  have shared : (⋃ i,R i ∩ W i) ∩ (⋃ i,K i)=⋃ i,R i ∩ K i := by
    ext x
    constructor
    · rintro ⟨hR,hK⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hR
      obtain ⟨j,hj⟩ := mem_iUnion.mp hK
      obtain rfl := same hi.2 (Or.inr ((H j).core_subset_window hj))
      exact mem_iUnion.mpr ⟨i,hi.1,hj⟩
    · intro hx
      obtain ⟨i,hi,hk⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i,hi,(H i).core_subset_window hk⟩,mem_iUnion.mpr ⟨i,hk⟩⟩
  refine ⟨(H false).pos,(H false).compact_T,isCompact_iUnion (fun i => (H i).compact_A),
    isClosed_iUnion_of_finite (fun i => (H i).closed_K),shared.symm ▸ isCompact_iUnion (fun i => (H i).compact_RK),?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ((H i).buffer z hi).trans (subset_iUnion W i)
  · rintro x ⟨ha,hw⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    apply mem_iUnion.mpr
    refine ⟨i,(H i).fill ⟨?_,hi⟩,hi⟩
    rcases ha with ha|ht
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ha
      obtain rfl := same hi (Or.inl hj)
      exact Or.inl hj
    · exact Or.inr ht
  · rintro x ⟨hR,_⟩
    obtain ⟨i,hr,hw⟩ := mem_iUnion.mp hR
    rcases (H i).cover ⟨hr,hw⟩ with (ha|ht)|hk
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i,ha⟩))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr (mem_iUnion.mpr ⟨i,hk⟩)
  · rintro x ⟨⟨ht,ha⟩,hw⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    obtain rfl := same hi (Or.inl hj)
    exact mem_iUnion.mpr ⟨i,(H i).sep ⟨⟨ht,hj⟩,hi⟩⟩
end MaterialCollar

namespace InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall MaterialCollar
open scoped ContDiff Manifold
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s b c ρ : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The buffer of the constructed material quotient is a fixed fraction
of the physical trench width. The annular shells are built from the
given outer and inner disk images. -/
theorem two_physical_windows (H : TubeData F i ν s b c) (hc : c ≤ 1/128)
    (hρ : 0 < ρ) (small : ρ ≤ b/2/16384) (O I : Bool → SmoothDiskEmbedding d)
    (apart : Disjoint (O false).image (O true).image)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image={z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z=b/2}) :
    Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b)
      (⋃ j,{z | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c z ≤ 0} ∩ faceWindow F i ν hs tube j b)
      (b/1024) := by
  have window j : faceWindow F i ν hs tube j b⊆(O j).image :=
    (faceWindow_subset_thickening F i ν hs tube j H.hb).trans ((thickening_subset_cthickening _ _).trans (buf j))
  apply Overlap.join
  · intro j
    have level := front j
    rw [image j] at level
    refine ⟨by linarith [H.hb],isCompact_roundedTubeBody F i ν hs tube H,
      (O j).isCompact_image.diff isOpen_interior,isClosed_windowCore F i ν hs tube H j,
      isCompact_reentrant_inter_windowCore F i ν hs tube H j,?_,?_,?_,?_⟩
    · intro z hz x hx
      apply windowCore_buffer F i ν hs tube H j hz
      change dist x z < 2*(b/1024) at hx
      change dist x z ≤ b/512
      linarith
    · rintro x ⟨h,hx⟩
      rw [image j] at h
      exact reentrant_nonpos_of_faceWindow F i ν hs tube H j hρ small (buf j) level hx h
    · rintro x ⟨h,hx⟩
      rw [image j]
      simpa only [mem_union,or_assoc] using reentrant_cover_of_faceWindow F i ν hs tube H hc j hρ small (buf j) level hx h
    · rintro x ⟨⟨ht,ha⟩,hx⟩
      rw [image j] at ha
      exact (annulus_inter_tube_subset_core F i ν hs tube H j hρ small (buf j) level hx ha ht).1
  · intro j k diff
    have sep : Disjoint (O j).image (O k).image := by
      cases j <;> cases k <;> first | exact (diff rfl).elim | exact apart | exact apart.symm
    exact sep.mono (window j) (union_subset sdiff_subset (window k))

end InnerCap
end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.two_physical_windows
