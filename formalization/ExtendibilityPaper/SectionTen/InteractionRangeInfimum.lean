import ExtendibilityPaper.SectionTen.InteractionRange

/-! The interaction range defined using open neighborhoods. The sharp
diameter bound is meaningful even for infinitely many distinct terms
whose diameters approach their supremum. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen.LocalHamiltonian
open Set FiniteSystem

variable {Ω ι E : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [PseudoMetricSpace E]
variable (K : LocalHamiltonian H ι) (p : Ω → E)

/-- Positive radii whose open neighborhoods contain the canonical
expansion of every finite site set. Testing singletons already detects
every pair of sites in each nonidentity term. -/
def expansionRadii : Set ℝ :=
  {r | 0 < r ∧ ∀ A : Finset Ω, K.canonicalExpansion A ⊆ {y | ∃ x ∈ A, dist (p x) (p y) < r}}

/-- A radius belongs precisely when the distance for every such pair
is strictly below it. This criterion includes the endpoint when the
supremum is positive and unattained. -/
theorem mem_expansionRadii_iff {r : ℝ} :
    r ∈ K.expansionRadii p ↔ 0 < r ∧
      ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (p x) (p y) < r := by
  constructor
  · rintro ⟨hr, expand⟩
    refine ⟨hr, ?_⟩
    intro i hi x hx y hy
    have touch : i ∈ K.touching {x} := ⟨hi,x,Finset.mem_singleton_self x,hx⟩
    have inSet : y ∈ K.canonicalExpansion {x} :=
      Or.inr (mem_iUnion₂.mpr ⟨i,touch,hy⟩)
    obtain ⟨z,hz,lt⟩ := expand {x} inSet
    simpa only [Finset.mem_singleton.mp hz] using lt
  · rintro ⟨hr, pairs⟩
    refine ⟨hr,?_⟩
    intro A y hy
    rcases hy with hy | hy
    · exact ⟨y,hy,by simpa using hr⟩
    · obtain ⟨i,⟨hi,x,hx,hxi⟩,hyi⟩ := mem_iUnion₂.mp hy
      exact ⟨x,hx,pairs i hi x hxi y hyi⟩

/-- Testing all physical regions in the manuscript gives the same radii as
testing finite registers. The physical region may contain points which
carry no spin. -/
theorem expansionRadii_iff_all_regions {r : ℝ} :
    r ∈ K.expansionRadii p ↔ 0 < r ∧ ∀ A : Set E,
      A ∪ ⋃ j ∈ {j | K.Q j ≠ 1 ∧ ∃ x ∈ K.support j, p x ∈ A},
        p '' (K.support j : Set Ω) ⊆ Metric.thickening r A := by
  rw [K.mem_expansionRadii_iff]
  constructor
  · rintro ⟨hr,bound⟩
    refine ⟨hr,?_⟩
    intro A y hy
    rcases hy with hy | hy
    · exact Metric.self_subset_thickening hr A hy
    · obtain ⟨j,⟨active,x,hx,inA⟩,z,hz,rfl⟩ := mem_iUnion₂.mp hy
      exact Metric.mem_thickening_iff.mpr ⟨p x,inA,by
        simpa only [dist_comm] using bound j active x hx z hz⟩
  · rintro ⟨hr,regions⟩
    refine ⟨hr,?_⟩
    intro j active x hx y hy
    have touched : K.Q j ≠ 1 ∧ ∃ z ∈ K.support j, p z ∈ ({p x} : Set E) :=
      ⟨active,x,hx,rfl⟩
    have near := regions {p x} (Or.inr (mem_iUnion₂.mpr ⟨j,touched,y,hy,rfl⟩))
    obtain ⟨z,hz,lt⟩ := Metric.mem_thickening_iff.mp near
    simpa only [Set.mem_singleton_iff.mp hz,dist_comm] using lt

/-- The infimum of admissible radii is the least nonnegative diameter
bound. This includes an empty interaction and an unattained supremum. -/
theorem infimum_expansionRadii_isLeast (finiteRange : (K.expansionRadii p).Nonempty) :
    IsLeast {r : ℝ | 0 ≤ r ∧
      ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (p x) (p y) ≤ r}
      (sInf (K.expansionRadii p)) := by
  have lower : ∀ r ∈ K.expansionRadii p, (0:ℝ) ≤ r := fun _ h => h.1.le
  refine ⟨⟨le_csInf finiteRange lower,?_⟩,?_⟩
  · intro i hi x hx y hy
    exact le_csInf finiteRange fun r hr => ((K.mem_expansionRadii_iff p).mp hr).2 i hi x hx y hy |>.le
  · rintro r ⟨hr, bound⟩
    by_contra! lt
    obtain ⟨w,hw,hw'⟩ := exists_between lt
    have admissible : w ∈ K.expansionRadii p :=
      ⟨hr.trans_lt hw,K.canonicalExpansion_subset_neighborhood p (hr.trans_lt hw) hw bound⟩
    exact (not_lt_of_ge (csInf_le ⟨0,lower⟩ admissible)) hw'

end ExtendibilityPaper.SectionTen.LocalHamiltonian
#print axioms ExtendibilityPaper.SectionTen.LocalHamiltonian.infimum_expansionRadii_isLeast
