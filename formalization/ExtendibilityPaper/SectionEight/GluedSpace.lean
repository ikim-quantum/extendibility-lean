import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing along marked copies of a boundary component (Definition 8.4)

The relation identifies only matched boundary points. In particular, two
unrelated preimages of the same physical point keep distinct tensor factors.
This module constructs the topological quotient and its physical map.
-/

namespace ExtendibilityPaper.SectionEight

variable {N M M' E : Type*}

/-- Exact equality relation on representatives of the glued region. The
right boundary parametrization includes the manuscript's diffeomorphism φ. -/
def seamRel (l : N ↪ M) (r : N ↪ M') : M ⊕ M' → M ⊕ M' → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ z, l z = x ∧ r z = y
  | .inr y, .inl x => ∃ z, l z = x ∧ r z = y

def seamSetoid (l : N ↪ M) (r : N ↪ M') : Setoid (M ⊕ M') where
  r := seamRel l r
  iseqv := by
    constructor
    · rintro (x | y) <;> rfl
    · rintro (x | x) (y | y) h <;> first | exact Eq.symm h | exact h
    · rintro (x | x) (y | y) (z | z) h k <;> simp only [seamRel] at *
      · exact h.trans k
      · subst y; exact k
      · obtain ⟨a, ha, har⟩ := h
        obtain ⟨b, hb, hbr⟩ := k
        have := r.injective (har.trans hbr.symm)
        subst b; exact ha.symm.trans hb
      · subst z; exact h
      · subst z; exact h
      · obtain ⟨a, hal, ha⟩ := h
        obtain ⟨b, hbl, hb⟩ := k
        have := l.injective (hal.trans hbl.symm)
        subst b; exact ha.symm.trans hb
      · subst y; exact k
      · exact h.trans k

abbrev Glued (l : N ↪ M) (r : N ↪ M') := Quotient (seamSetoid l r)

namespace Glued

variable (l : N ↪ M) (r : N ↪ M')

def left (x : M) : Glued l r := Quotient.mk _ (.inl x)
def right (y : M') : Glued l r := Quotient.mk _ (.inr y)

theorem left_injective : Function.Injective (left l r) := fun _ _ h => Quotient.exact h
theorem right_injective : Function.Injective (right l r) := fun _ _ h => Quotient.exact h

theorem left_eq_right_iff {x : M} {y : M'} : left l r x = right l r y ↔
    ∃ z, l z = x ∧ r z = y := by
  change Quotient.mk (seamSetoid l r) (.inl x) = Quotient.mk _ (.inr y) ↔ _
  exact ⟨Quotient.exact, fun h => Quotient.sound (s := seamSetoid l r) h⟩

variable (f : M → E) (g : M' → E) (agree : ∀ z, f (l z) = g (r z))

def physicalMap : Glued l r → E := Quotient.lift (Sum.elim f g) (by
  rintro (x | y) (x' | y') h
  · exact congrArg f h
  · obtain ⟨z, rfl, rfl⟩ := h; exact agree z
  · obtain ⟨z, rfl, rfl⟩ := h; exact (agree z).symm
  · exact congrArg g h)

@[simp] theorem physicalMap_left (x : M) : physicalMap l r f g agree (left l r x) = f x := rfl
@[simp] theorem physicalMap_right (y : M') : physicalMap l r f g agree (right l r y) = g y := rfl

variable [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace E]

theorem continuous_physicalMap (hf : Continuous f) (hg : Continuous g) :
    Continuous (physicalMap l r f g agree) :=
  continuous_quot_lift _ (hf.sumElim hg)

theorem compact_glued [CompactSpace M] [CompactSpace M'] :
    CompactSpace (Glued l r) := inferInstance

/-- A compact glued source has proper physical map into a Hausdorff space. -/
theorem isCompact_preimage_physicalMap [CompactSpace M] [CompactSpace M'] [T2Space E]
    (hf : Continuous f) (hg : Continuous g) {K : Set E} (hK : IsCompact K) :
    IsCompact (physicalMap l r f g agree ⁻¹' K) :=
  (hK.isClosed.preimage (continuous_physicalMap l r f g agree hf hg)).isCompact

end Glued
end ExtendibilityPaper.SectionEight
