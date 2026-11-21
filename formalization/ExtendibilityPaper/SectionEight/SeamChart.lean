import ExtendibilityPaper.SectionEight.GluedSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! The chart across the glued surface in Lemma 8.5. The two closed half
collars use the same signed normal coordinate and form one product collar.
The chart is proved using the quotient topology, including at height zero. -/

noncomputable section
namespace ExtendibilityPaper.SectionEight

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def includeSet {S T : Set X} (h : S ⊆ T) : S ↪ T :=
  ⟨Set.inclusion h, Set.inclusion_injective h⟩

/-- Compact chart pieces which meet along their common closed face glue
homeomorphically to their union. The map is the identity on each piece. -/
def chartOfCompactPieces (L R : Set X) [CompactSpace L] [CompactSpace R]
    (cover : ∀ x, x ∈ L ∨ x ∈ R) :
    Glued (includeSet (Set.inter_subset_left : L ∩ R ⊆ L))
      (includeSet (Set.inter_subset_right : L ∩ R ⊆ R)) ≃ₜ X := by
  let l := includeSet (Set.inter_subset_left : L ∩ R ⊆ L)
  let r := includeSet (Set.inter_subset_right : L ∩ R ⊆ R)
  let F := Glued.physicalMap l r Subtype.val Subtype.val (fun _ => rfl)
  have hF : Continuous F := Glued.continuous_physicalMap l r _ _ _ continuous_subtype_val continuous_subtype_val
  have hinj : Function.Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    rintro (u | u) (v | v) h
    · exact congrArg (Glued.left l r) (Subtype.ext h)
    · change u.val = v.val at h
      apply (Glued.left_eq_right_iff l r).mpr
      exact ⟨⟨u.val, u.property, h.symm ▸ v.property⟩, rfl, Subtype.ext h⟩
    · change u.val = v.val at h
      symm
      apply (Glued.left_eq_right_iff l r).mpr
      exact ⟨⟨v.val, v.property, h ▸ u.property⟩, rfl, Subtype.ext h.symm⟩
    · exact congrArg (Glued.right l r) (Subtype.ext h)
  have hsur : Function.Surjective F := by
    intro x
    rcases cover x with hx | hx
    · exact ⟨Glued.left l r ⟨x,hx⟩, rfl⟩
    · exact ⟨Glued.right l r ⟨x,hx⟩, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsur⟩) hF

variable (N : Type*) [TopologicalSpace N] [CompactSpace N] [T2Space N]

/-- The closed signed collar. The normal coordinate takes values in [-r,r]. -/
abbrev Slab (r : ℝ) := N × Set.Icc (-r) r

abbrev lower (r : ℝ) : Set (Slab N r) := {p | p.2.val ≤ 0}
abbrev upper (r : ℝ) : Set (Slab N r) := {p | 0 ≤ p.2.val}

/-- The two collars in the seam chart of Lemma 8.5 joined at t=0. -/
def normalCollarChart (r : ℝ) :
    Glued (includeSet (Set.inter_subset_left : lower N r ∩ upper N r ⊆ lower N r))
      (includeSet (Set.inter_subset_right : lower N r ∩ upper N r ⊆ upper N r)) ≃ₜ Slab N r := by
  have hc : Continuous (fun p : Slab N r => p.2.val) := continuous_subtype_val.comp continuous_snd
  letI : CompactSpace (lower N r) := isCompact_iff_compactSpace.mp (isClosed_le hc continuous_const).isCompact
  letI : CompactSpace (upper N r) := isCompact_iff_compactSpace.mp (isClosed_le continuous_const hc).isCompact
  exact chartOfCompactPieces _ _ (fun p => le_total p.2.val 0)

end ExtendibilityPaper.SectionEight
