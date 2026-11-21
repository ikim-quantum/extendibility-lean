import ExtendibilityPaper.SectionEight.GluedSource
import ExtendibilityPaper.SectionNine.ShorteningPatches

/-! The connected target register of the shortened hairpin is obtained
by gluing the proximal material to the embedded shortened tube across a
straight overlap. The two cut positions determine both the patch cover
and the actual frontier estimate on the quotient. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Set Topology SectionEight ImmersedConstraints
variable {N M T : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace T]
variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable (l : N ↪ M) (k : N ↪ T) (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k)
variable (s : Source H M) (t : Source H T) (hag : ∀z, s.map (l z)=t.map (k z))
local notation "left" => Glued.left l k
local notation "right" => Glued.right l k
local notation "f" => Glued.physicalMap l k s.map t.map hag

omit [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace T] in
theorem cover : (range left ∪ range right : Set (Glued l k))=univ := by
  apply eq_univ_of_forall
  intro p
  induction p using Quotient.inductionOn with
  | _ z => cases z with
           | inl x => exact Or.inl ⟨x,rfl⟩
           | inr y => exact Or.inr ⟨y,rfl⟩

omit [TopologicalSpace N] in
/-- Only the nonoverlapping parts of the parents need to obey the cut
conditions. These estimates derive open neighborhoods in the quotient. -/
theorem bands {a b : ℝ}
    (hL : ∀ x : M, a < s.map x 0 → x ∈ range l)
    (hT : ∀ y : T, t.map y 0 < b → y ∈ range k) :
    {p | a < f p 0} ⊆ interior (range right) ∧
      {p | f p 0 < b} ⊆ interior (range left) := by
  have hcont : Continuous (fun p => f p 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (Glued.continuous_physicalMap l k s.map t.map hag
      s.continuous_map t.continuous_map)
  constructor
  · apply interior_maximal _ (isOpen_lt continuous_const hcont)
    intro p hp
    induction p using Quotient.inductionOn with
    | _ z =>
      cases z with
      | inr y => exact ⟨y,rfl⟩
      | inl x =>
        obtain ⟨n,hn⟩ := hL x hp
        exact ⟨k n,((Glued.left_eq_right_iff l k).mpr ⟨n,hn,rfl⟩).symm⟩
  · apply interior_maximal _ (isOpen_lt hcont continuous_const)
    intro p hp
    induction p using Quotient.inductionOn with
    | _ z =>
      cases z with
      | inl x => exact ⟨x,rfl⟩
      | inr y =>
        obtain ⟨n,hn⟩ := hT y hp
        exact ⟨l n,(Glued.left_eq_right_iff l k).mpr ⟨n,rfl,hn⟩⟩

private theorem local_from_parent {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (he : IsClosedEmbedding e) (g : Y → E)
    (hi : IsLocallyInjective (g ∘ e)) {p : Y} (hp : p ∈ interior (range e)) :
    ∃ U, IsOpen U ∧ p∈U ∧ U.InjOn g := by
  obtain ⟨x,rfl⟩ := interior_subset hp
  obtain ⟨V,hV,hx,hinj⟩ := hi x
  let U := interior (range e) \ (e '' Vᶜ)
  refine ⟨U,isOpen_interior.sdiff (he.isClosedMap _ hV.isClosed_compl),⟨hp,?_⟩,?_⟩
  · rintro ⟨y,hy,hyx⟩
    exact hy (he.injective hyx ▸ hx)
  · rintro y hy z hz h
    obtain ⟨x₁,rfl⟩ := interior_subset hy.1
    obtain ⟨x₂,rfl⟩ := interior_subset hz.1
    have h₁ : x₁∈V := by by_contra h'; exact hy.2 ⟨_,h',rfl⟩
    have h₂ : x₂∈V := by by_contra h'; exact hz.2 ⟨_,h',rfl⟩
    exact congrArg e (hinj h₁ h₂ h)

/-- A genuine occurrence source on the joined material. Local injectivity
across the join is derived from the two collars on the axial overlap. -/
def source {a b : ℝ} (hab : a < b)
    (hL : ∀ x : M, a < s.map x 0 → x ∈ range l)
    (hT : ∀ y : T, t.map y 0 < b → y ∈ range k) : Source H (Glued l k) where
  map := f
  continuous_map := Glued.continuous_physicalMap l k s.map t.map hag s.continuous_map t.continuous_map
  locally_injective := by
    intro p
    obtain ⟨ho,hi⟩ := bands l k s t hag hL hT
    by_cases h : a < f p 0
    · exact local_from_parent right (Glued.closedEmbedding_right l k hl hk.continuous) f
        t.locally_injective (ho h)
    · exact local_from_parent left (Glued.closedEmbedding_left l k hl.continuous hk) f
        s.locally_injective (hi (lt_of_le_of_lt (le_of_not_gt h) hab))

/-- Every physical consistency query on any subregion of this joined
source belongs entirely to the protected proximal parent or to the tube. -/
theorem patch_cover [CompactSpace M] [CompactSpace T] {a b R r : ℝ} (hr : 0 < r)
    (gap : 2*r ≤ b-a)
    (hL : ∀ x : M, a < s.map x 0 → x ∈ range l)
    (hT : ∀ y : T, t.map y 0 < b → y ∈ range k)
    {U : Set (Hairpin.Ambient d)} {W : Set (Glued l k)}
    (q : ReferenceQuery (source l k hl hk s t hag (by linarith : a<b) hL hT) U W R r) :
    q.branch.patch ⊆ range left ∨ q.branch.patch ⊆ range right := by
  obtain ⟨ho,hi⟩ := bands l k s t hag hL hT
  apply Retraction.query_dichotomy_of_collar _ q (by rw [cover]; exact subset_univ _) gap
  · intro x hx _
    apply le_of_not_gt
    exact fun h => hx.2 (ho h)
  · exact fun x _ _ h => interior_subset (hi h)

end ExtendibilityPaper.SectionNine.HairpinJoin
