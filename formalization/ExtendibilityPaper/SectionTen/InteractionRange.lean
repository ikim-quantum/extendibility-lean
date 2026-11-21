import ExtendibilityPaper.SectionTen.LocalHamiltonian

/-! Canonical interaction expansion and the support-cover consequence of
the range bound from Section 10. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen.LocalHamiltonian
open FiniteSystem

variable {Ω ι E : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)

/-- The nonidentity terms touching `A`, i.e. the manuscript's `Γ_H(A)`. -/
def touching (A : Finset Ω) : Set ι :=
  {i | K.Q i ≠ 1 ∧ ∃ x ∈ A, x ∈ K.support i}

/-- The canonical expansion includes the original sites and every site of
a nonidentity term touching them. -/
def canonicalExpansion (A : Finset Ω) : Set Ω :=
  (A : Set Ω) ∪ ⋃ i ∈ K.touching A, (K.support i : Set Ω)

theorem canonicalExpansion_subset_neighborhood [PseudoMetricSpace E]
    (p : Ω → E) {r ℓ : ℝ} (h0 : 0 < ℓ) (hr : r < ℓ)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (p x) (p y) ≤ r)
    (A : Finset Ω) :
    K.canonicalExpansion A ⊆ {y | ∃ x ∈ A, dist (p x) (p y) < ℓ} := by
  intro y hy
  rcases hy with hy | hy
  · exact ⟨y, hy, by simpa using h0⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ht, hiy⟩ := Set.mem_iUnion.mp hi
    obtain ⟨hq, x, hx, hix⟩ := ht
    exact ⟨x, hx, (hdiam i hq x hix y hiy).trans_lt hr⟩

/-- Terms of diameter at most `r` cannot bridge the two pieces missed by
opposite members of a cover, if those pieces are farther apart than `r`.
This is the range argument in `lemma:ltqo_to_sltqo` and `lemma:ABC_recovery`. -/
theorem term_cover_of_range [PseudoMetricSpace E] (p : Ω → E) {r : ℝ}
    (hdiam : ∀ i, ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (p x) (p y) ≤ r)
    {U V W : Finset Ω}
    (hsep : ∀ x ∈ W, x ∉ U → ∀ y ∈ W, y ∉ V → r < dist (p x) (p y)) :
    ∀ i, K.support i ⊆ W → K.support i ⊆ U ∨ K.support i ⊆ V := by
  intro i hi
  by_cases hU : K.support i ⊆ U
  · exact Or.inl hU
  · obtain ⟨x, hx, hxu⟩ := Finset.not_subset.mp hU
    refine Or.inr fun y hy => ?_
    by_contra hyv
    exact (not_lt_of_ge (hdiam i x hx y hy)) (hsep x (hi hx) hxu y (hi hy) hyv)

end ExtendibilityPaper.SectionTen.LocalHamiltonian
