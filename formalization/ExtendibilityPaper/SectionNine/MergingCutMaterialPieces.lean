import ExtendibilityPaper.SectionNine.MergingCutEndPhysical

/-! The physical end regions are the actual two components on the annular
side of the material cuts. Each meets the middle on its own cutting disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
private theorem end_image {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {T A K W R : Set X} {r : ℝ}
    (Q : MaterialCollar.Overlap T A K W R r) (P : Set X) :
    Q.phys '' (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' P)) = (A ∪ (R ∩ K)) ∪ (T ∩ P) := by
  ext x
  constructor
  · rintro ⟨_,(⟨y,rfl⟩|⟨t,ht,rfl⟩),rfl⟩
    · exact Or.inl y.property
    · exact Or.inr ⟨t.property,ht⟩
  · rintro (hy|⟨ht,hp⟩)
    · let y : ↥Q.annulusPiece := ⟨x,hy⟩
      exact ⟨Q.annulusPoint y,Or.inl (mem_range_self y),rfl⟩
    · let p : ↥T := ⟨x,ht⟩
      exact ⟨Q.tubePoint p,Or.inr ⟨p,hp,rfl⟩,rfl⟩

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
variable {b c r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding d)
local notation "W" => fun j => faceWindow F i ν hs tube j b
local notation "ends" => raisedEndCaps F i ν hs tube b
local notation "slab" => fun j => cutEndSlab F i ν hs tube j b
local notation "cut" => fun j => attachingDisk F i ν hs tube j (7*b/8) (11/784)
set_option quotPrecheck false in
local notation "E" => fun j => physicalCutEnd F i ν hs tube j (O j).image (I j).image b c
variable (buf : ∀ j,cthickening b (capImage F i j)⊆(O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b)
      (⋃ j,{x | reentrantTrench F (F.outwardNormal ν hs tube) (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x≤0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "A" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends))
set_option quotPrecheck false in
local notation "M" => (Q.tubePoint '' (Subtype.val ⁻¹' centralCutRegion F i ν hs tube b))

private theorem raised_eq : ends=⋃ j,slab j := by
  ext x
  constructor
  · rintro ⟨j,q,hq,n,hn,eq⟩; exact mem_iUnion.mpr ⟨j,(q,n),⟨hq,hn⟩,eq⟩
  · intro hx
    obtain ⟨j,⟨q,n⟩,⟨hq,hn⟩,eq⟩ := mem_iUnion.mp hx
    exact ⟨j,q,hq,n,hn,eq⟩

include H buf in
private theorem window_outer (j : Bool) : W j⊆(O j).image :=
  (faceWindow_subset_thickening F i ν hs tube j H.hb).trans ((thickening_subset_cthickening _ _).trans (buf j))

include H buf in
private theorem slab_outer (j : Bool) : slab j⊆(O j).image := by
  rintro _ ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩
  have hb := H.hb
  have lo : 0<n := by linarith [hn.1]
  apply buf j
  apply mem_cthickening_of_dist_le _ (F.boundaryMap q) _ _ (show F.boundaryMap q∈capImage F i j from ⟨q,hq,rfl⟩)
  exact (F.toImmersedRegion.normalTube_dist outN q n).trans_le (by rw [abs_of_pos lo]; linarith [hn.2])

include H buf in
theorem physicalCutEnd_subset_outer (j : Bool) : E j⊆(O j).image := by
  rintro x ((h|h)|h)
  · exact h.1
  · exact window_outer F i ν hs tube H O buf j (windowCore_subset_faceWindow F i ν hs tube j H.hb h.2)
  · exact slab_outer F i ν hs tube H O buf j h.2

include H buf apart in
/-- The image of all annular-side material is exactly the union of the two
physical ends, retaining the actual reentrant fillets. -/
theorem material_cut_ends_image : Q.phys '' A=⋃ j,E j := by
  have dis {j k : Bool} (ne : j≠k) : Disjoint (O j).image (O k).image := by
    cases j <;> cases k <;> first | exact (ne rfl).elim | exact apart | exact apart.symm
  rw [end_image Q ends,raised_eq F i ν hs tube]
  ext x
  constructor
  · rintro ((sh|⟨rw,ck⟩)|⟨ht,he⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp sh
      exact mem_iUnion.mpr ⟨j,Or.inl (Or.inl hj)⟩
    · obtain ⟨j,hr,hw⟩ := mem_iUnion.mp rw
      obtain ⟨k,hk⟩ := mem_iUnion.mp ck
      have eq : j=k := by
        by_contra ne
        have left : x∈(O j).image := window_outer F i ν hs tube H O buf j hw
        have right : x∈(O k).image := window_outer F i ν hs tube H O buf k (windowCore_subset_faceWindow F i ν hs tube k H.hb hk)
        exact disjoint_left.mp (dis ne) left right
      subst k
      exact mem_iUnion.mpr ⟨j,Or.inl (Or.inr ⟨hr,hk⟩)⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨j,Or.inr ⟨ht,hj⟩⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rcases hj with (shell|⟨hr,core⟩)|⟨ht,sl⟩
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j,shell⟩))
    · exact Or.inl (Or.inr ⟨mem_iUnion.mpr ⟨j,hr,windowCore_subset_faceWindow F i ν hs tube j H.hb core⟩,mem_iUnion.mpr ⟨j,core⟩⟩)
    · exact Or.inr ⟨ht,mem_iUnion.mpr ⟨j,sl⟩⟩

include H buf apart in
/-- The middle and two closed ends cover the native quotient. The two
ends are disjoint and the middle meets each on the correct tube disk. -/
theorem three_material_cut_pieces :
    let B : Bool → Set Q.Bridge := fun j => A ∩ Q.phys ⁻¹' (O j).image
    (∀ j,IsClosed (B j) ∧ Q.phys '' B j=E j ∧
      M ∩ B j=Q.tubePoint '' (Subtype.val ⁻¹' cut j)) ∧
      Disjoint (B false) (B true) ∧ M ∪ (B false ∪ B true)=univ := by
  intro B
  obtain ⟨_,closed,covers,disks⟩ := material_cut_decomposition F i ν hs tube H Q
  have img := material_cut_ends_image F i ν hs tube H O I buf apart Q
  have unique {x} {j k : Bool} (pj : x∈(O j).image) (pk : x∈(O k).image) : j=k := by
    cases j <;> cases k <;> first | rfl | exact (disjoint_left.mp apart pj pk).elim | exact (disjoint_left.mp apart pk pj).elim
  have cutOuter (j : Bool) : cut j⊆(O j).image := by
    change attachingDisk F i ν hs tube j (7*b/8) (11/784) ⊆ _
    rw [←tube_cut_eq_disk F i ν hs tube H j]
    rintro x ⟨⟨q,hq,rfl⟩,_⟩
    exact slab_outer F i ν hs tube H O buf j ⟨(q,7*b/16),⟨hq,⟨le_rfl,by linarith [H.hb]⟩⟩,rfl⟩
  have project {p} (hp : p∈A) : ∃ j,Q.phys p∈E j :=
    mem_iUnion.mp (img ▸ mem_image_of_mem Q.phys hp)
  have unionEq : B false ∪ B true=A := by
    ext p
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hp
      obtain ⟨j,hj⟩ := project hp
      have h := physicalCutEnd_subset_outer F i ν hs tube H O I buf j hj
      cases j <;> first | exact Or.inl ⟨hp,h⟩ | exact Or.inr ⟨hp,h⟩
  refine ⟨fun j => ⟨closed.inter ((O j).isCompact_image.isClosed.preimage Q.continuous_phys),?_,?_⟩,
    disjoint_left.mpr (fun _ hp hq => disjoint_left.mp apart hp.2 hq.2),unionEq ▸ covers⟩
  · ext x
    constructor
    · rintro ⟨p,⟨hp,ho⟩,rfl⟩
      obtain ⟨k,hk⟩ := project hp
      exact unique (physicalCutEnd_subset_outer F i ν hs tube H O I buf k hk) ho ▸ hk
    · intro h
      obtain ⟨p,hp,eq⟩ := (show x∈Q.phys '' A from img.symm ▸ mem_iUnion.mpr ⟨j,h⟩)
      exact ⟨p,⟨hp,(show Q.phys p∈(O j).image from eq ▸ physicalCutEnd_subset_outer F i ν hs tube H O I buf j h)⟩,eq⟩
  · ext p
    constructor
    · rintro ⟨hm,ha,ho⟩
      obtain ⟨q,hq,rfl⟩ := (show p∈Q.tubePoint '' (Subtype.val ⁻¹' (⋃ j,cut j)) from disks ▸ ⟨hm,ha⟩)
      obtain ⟨k,hk⟩ := mem_iUnion.mp hq
      exact ⟨q,unique (cutOuter k hk) ho ▸ hk,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      have both : Q.tubePoint q∈M ∩ A := disks.symm ▸ ⟨q,mem_iUnion.mpr ⟨j,hq⟩,rfl⟩
      exact ⟨both.1,both.2,cutOuter j hq⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.three_material_cut_pieces
