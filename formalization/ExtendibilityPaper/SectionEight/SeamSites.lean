import ExtendibilityPaper.SectionEight.GluedSource
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-! When the seam contains no sites, the Hilbert-space labels on the two
parents give a disjoint decomposition of the labels on the glued source. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight.Glued
open Set ImmersedConstraints
variable {E M M' N : Type*} [MetricSpace E] [TopologicalSpace M] [TopologicalSpace M']
variable {H : AmbientSpinSystem E} (s : Source H M) (t : Source H M')
variable (l : N ↪ M) (k : N ↪ M') (agree : ∀ z, s.map (l z) = t.map (k z))
variable (inj : IsLocallyInjective (physicalMap l k s.map t.map agree))

/-- Any locally injective boundary quotient is a source for the existing
quantum site and partial-trace machinery. -/
def source : Source H (Glued l k) :=
  ⟨physicalMap l k s.map t.map agree, continuous_physicalMap _ _ _ _ _ s.continuous_map t.continuous_map, inj⟩

def leftEmbedding : SourceEmbedding s (source s t l k agree inj) :=
  ⟨left l k, left_injective l k, fun _ => rfl⟩

def rightEmbedding : SourceEmbedding t (source s t l k agree inj) :=
  ⟨right l k, right_injective l k, fun _ => rfl⟩

/-- A spin on another sheet at the same physical position keeps its own
label. Only genuine occurrences on the marked seam could be duplicated. -/
def occurrenceEquiv (hs : ∀ z i, s.map (l z) ≠ H.position i) :
    (s.Occurrence ⊕ t.Occurrence) ≃ (source s t l k agree inj).Occurrence := by
  let L := leftEmbedding s t l k agree inj
  let R := rightEmbedding s t l k agree inj
  let m := Sum.elim L.occurrenceMap R.occurrenceMap
  have hdis (a : s.Occurrence) (b : t.Occurrence) : L.occurrenceMap a ≠ R.occurrenceMap b := by
    intro he
    have hxy := congrArg (fun x : (source s t l k agree inj).Occurrence => x.val.2) he
    obtain ⟨z,hz,_⟩ := (left_eq_right_iff l k).mp hxy
    exact hs z a.val.1 ((congrArg s.map hz).trans a.property)
  apply Equiv.ofBijective m
  constructor
  · rintro (a | b) (a' | b') he
    · exact congrArg Sum.inl (L.occurrenceMap_injective he)
    · exact (hdis a b' he).elim
    · exact (hdis a' b he.symm).elim
    · exact congrArg Sum.inr (R.occurrenceMap_injective he)
  · rintro ⟨⟨i,x⟩, hx⟩
    induction x using Quotient.inductionOn with
    | _ y =>
      rcases y with a | b
      · exact ⟨.inl ⟨(i,a), hx⟩,rfl⟩
      · exact ⟨.inr ⟨(i,b), hx⟩,rfl⟩

end ExtendibilityPaper.SectionEight.Glued
