import ExtendibilityPaper.SectionTen.ComplementaryLTQO
import ExtendibilityPaper.SectionTen.RangeGeometry

/-! Ordinary LTQO implies spherical LTQO when the outer and inner
lost pieces are separated by the radial buffer of Lemma 10.4. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem LocalPurifiabilityEntropy
variable {Ω : Type u} {ι E : Type*} [DecidableEq Ω] [PseudoMetricSpace E]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

theorem radial_ltqo_to_spherical (K : LocalHamiltonian H ι) (pos : Ω → E)
    {T : Set E} (hT : T.Nonempty) {r ℓ L : ℝ} (hr : r ≤ ℓ)
    {Y O M C W X : Finset Ω} (hd : Disjoint Y W) (hOM : O ⊆ M) (hMC : M ⊆ C)
    (hCW : C ⊆ W) (hWX : W ⊆ X) (hX : X ⊆ Y ∪ W)
    (hY : ∀ x ∈ Y, pos x ∉ Metric.thickening L T)
    (hinner : ∀ y ∈ C, y ∉ O → pos y ∈ Metric.thickening (L-ℓ) T)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (pos x) (pos y) ≤ r)
    (ψ : QState (Basis H (Y ∪ W))) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ)
    (hin : K.LTQO hWX)
    (hout : K.LTQO (Finset.union_subset_union (Finset.Subset.refl Y) hMC)) :
    SphericalLTQO K hOM hMC hCW hWX := by
  apply ltqo_to_sphericalLTQO_nontrivial K hd hOM hMC hCW hWX hX ψ hp hz hin hout
  intro i hq hi
  by_cases h : K.support i ⊆ C
  · exact Or.inl h
  obtain ⟨x,hx,hxC⟩ := Finset.not_subset.mp h
  have hxY := (Finset.mem_union.mp (hi hx)).resolve_right hxC
  right
  intro y hy
  by_contra hyo
  have hyY : y ∉ Y := fun h => hyo (Finset.mem_union_left _ h)
  have hyO : y ∉ O := fun h => hyo (Finset.mem_union_right _ h)
  have hyC := (Finset.mem_union.mp (hi hy)).resolve_left hyY
  have hxL : L ≤ Metric.infDist (pos x) T := le_of_not_gt fun h =>
    hY x hxY ((Metric.mem_thickening_iff_infDist_lt hT).mpr h)
  have hyL := (Metric.mem_thickening_iff_infDist_lt hT).mp (hinner y hyC hyO)
  have hxy : Metric.infDist (pos x) T ≤ Metric.infDist (pos y) T + dist (pos x) (pos y) :=
    Metric.infDist_le_infDist_add_dist
  linarith [hdiam i hq x hx y hy]

end ExtendibilityPaper.SectionTen
