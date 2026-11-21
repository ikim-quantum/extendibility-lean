import ExtendibilityPaper.SectionTen.InteractionRange
import ExtendibilityPaper.SectionTen.LocalExtendibility
import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Geometry.HalfLipschitzPair

/-! Interaction diameters and the actual paired-hemisphere configuration
give the term cover in Theorem 10.16. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem
open scoped Topology

universe u
variable {Ω : Type u} {ι M : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

local macro "site_sets" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [FiniteLocalAxioms.Configuration.support,
    FiniteLocalAxioms.Configuration.input, Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at * <;> grind))

/-- The enlarged cap is outside the stronger configuration. Any original
term crossing its interior and its exterior would exceed the range. -/
theorem completed_term_cover_of_range [PseudoMetricSpace M] (K : LocalHamiltonian H ι)
    (pos : Ω → M) {r : ℝ} {A B Z : Finset Ω} (hd : Disjoint B A) (hZA : Z ⊆ A)
    (p : FiniteLocalAxioms.Configuration Ω) (hp : p.support ⊆ Z)
    (P : Operator (Basis H (B ∪ (A \ Z)))) (hP : IsStarProjection P)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (pos x) (pos y) ≤ r)
    (hsep : ∀ x ∈ p.C, ∀ y ∈ A, y ∉ p.support → r < dist (pos x) (pos y)) :
    let K' := K.addCap A (B ∪ (A \ Z)) P hP
    ∀ i, K'.Q i ≠ 1 → K'.support i ⊆ (B ∪ A) \ p.D →
      K'.support i ⊆ ((B ∪ A) \ p.support) ∪ p.input ∨ K'.support i ⊆ p.input ∪ p.C := by
  intro K' i hn hi
  cases i with
  | none =>
    left
    change B ∪ (A \ Z) ⊆ ((B ∪ A) \ p.support) ∪ p.input
    site_sets
  | some j =>
    change K.Q j.val ≠ 1 at hn
    change K.support j.val ⊆ (B ∪ A) \ p.D at hi
    change K.support j.val ⊆ _ ∨ K.support j.val ⊆ _
    by_cases hl : K.support j.val ⊆ ((B ∪ A) \ p.support) ∪ p.input
    · exact Or.inl hl
    obtain ⟨x,hx,hleft⟩ := Finset.not_subset.mp hl
    have hxC : x ∈ p.C := by have h := hi hx; site_sets
    right
    intro y hy
    by_contra hr
    have hyA := j.property hy
    have hyOut : y ∉ p.support := by have h := hi hy; site_sets
    exact (not_lt_of_ge (hdiam j.val hn x hx y hy)) (hsep x hxC y hyA hyOut)

/-- The old cap's canonical expansion misses the smaller hole as soon as
the two physical boundaries are separated by more than the interaction diameter. -/
theorem canonicalExpansion_misses_inner [PseudoMetricSpace M] (K : LocalHamiltonian H ι)
    (pos : Ω → M) {r : ℝ} {A Z I : Finset Ω} (hZI : Z ⊆ I)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (pos x) (pos y) ≤ r)
    (hsep : ∀ x ∈ A \ I, ∀ y ∈ Z, r < dist (pos x) (pos y)) :
    K.canonicalExpansion (A \ I) ∩ (A : Set Ω) ⊆ (A \ Z : Finset Ω) := by
  rintro y ⟨h,hA⟩
  refine Finset.mem_sdiff.mpr ⟨hA,fun hy => ?_⟩
  rcases h with h | h
  · exact (Finset.mem_sdiff.mp h).2 (hZI hy)
  obtain ⟨i,ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨⟨hn,x,hx,hi⟩,hiy⟩ := Set.mem_iUnion.mp ht
  exact (not_lt_of_ge (hdiam i hn x hi y hiy)) (hsep x hx y hy)

/-- Strict radial sublevels with a width at least the interaction range
satisfy the separation needed for enlarging the commuting cap. -/
theorem sublevel_range_separation [PseudoMetricSpace M] (pos : Ω → M)
    {T : Set M} (hT : T.Nonempty) {r z i : ℝ} (hr : r ≤ i - z)
    {A Z I : Finset Ω} (hZ : ∀ y ∈ Z, pos y ∈ Metric.thickening z T)
    (hI : ∀ x ∈ A, pos x ∈ Metric.thickening i T → x ∈ I) :
    ∀ x ∈ A \ I, ∀ y ∈ Z, r < dist (pos x) (pos y) := by
  intro x hx y hy
  obtain ⟨hxa,hxi⟩ := Finset.mem_sdiff.mp hx
  have hxo : i ≤ Metric.infDist (pos x) T := by
    apply le_of_not_gt
    exact fun h => hxi (hI x hxa ((Metric.mem_thickening_iff_infDist_lt hT).mpr h))
  have hyo := (Metric.mem_thickening_iff_infDist_lt hT).mp (hZ y hy)
  have hxy : Metric.infDist (pos x) T ≤ Metric.infDist (pos y) T + dist (pos x) (pos y) :=
    Metric.infDist_le_infDist_add_dist
  linarith

open Geometry Geometry.MicroRecipe

/-- A ball of radius `a` around a site of `C` stays in the same bounded
complementary component of the actual hemisphere pair. This proves the
range gap for the full standard family, including nonsmooth sheets. -/
theorem hemisphere_configuration_gap {n : ℕ} {R a r : ℝ} (ha : 0 < a) (hr : r < a)
    (f : HalfLipschitzPair n R) (S : AmbientSpinSystem (Ambient (n+1)))
    (hb : Bornology.IsBounded (f.configuration a).support) :
    let p := (f.configuration a).ambientConfiguration S hb
    ∀ x ∈ p.C, ∀ y, y ∉ p.support → r < dist (S.position x) (S.position y) := by
  intro p x hx y hy
  have hx' := ((f.configuration a).mem_ambientConfiguration_C S hb x).mp hx
  change S.position x ∈ f.interior \ (Metric.thickening a f.lowerSheet ∪ Metric.thickening a f.upperSheet) at hx'
  have hball : Metric.ball (S.position x) a ⊆ f.boundaryᶜ := by
    intro z hz hboundary
    have hz' : dist (S.position x) z < a := by simpa only [Metric.mem_ball, dist_comm] using hz
    rcases hboundary with h | h
    · exact hx'.2 (Or.inl (Metric.mem_thickening_iff.mpr ⟨z,h,hz'⟩))
    · exact hx'.2 (Or.inr (Metric.mem_thickening_iff.mpr ⟨z,h,hz'⟩))
  by_contra! hbad
  have hyb : S.position y ∈ Metric.ball (S.position x) a := by
    rw [Metric.mem_ball, dist_comm]
    exact hbad.trans_lt hr
  have hcomp := (convex_ball (S.position x) a).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self ha) hball hyb
  have hyInside : S.position y ∈ f.interior := by
    refine ⟨hball hyb,?_⟩
    rw [← connectedComponentIn_eq hcomp]
    exact hx'.1.2
  apply hy
  apply ((f.configuration a).mem_ambientConfiguration_support S hb y).mpr
  rw [HalfLipschitzPair.configuration, Configuration.fromRegions_support]
  exact Or.inl (Or.inl hyInside)

end ExtendibilityPaper.SectionTen
