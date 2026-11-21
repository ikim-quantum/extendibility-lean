import ExtendibilityPaper.SectionTen.AbstractCompletionWindow

/-! Interaction range and the strong configuration in Theorem 10.16.

* **Definition of `r_H`.** With open neighborhoods `A^{+x}`, a radius `x` is
  admissible when it exceeds every distance inside a nonidentity term, and a
  distance that is attained is not admissible at that value. Taking the
  infimum of admissible positive radii gives the sharp nonnegative bound
  even when the supremum of the interaction diameters is unattained.
* **Range gap of `C̃`.** A site of `C̃` is at distance at least `2a` from
  every point outside `λ(a, f)`: a segment leaving the enclosed region
  crosses a hemisphere, and both ends are at distance at least `a` from it.
  The term cover in Theorem `thm:LTQO_local_extendibility` therefore holds
  for `r_H < 2a`, in particular at the lower edge `a = r_H`.
* **Theorem 10.16** in its literal form: assumptions (1)–(3) for
  `λ(a, f) ≥ λ(r₀, f)`, with the completion on the window and one abstract
  site, and no further LTQO condition or window. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionTen
open FiniteSystem

section RangeDefinition
universe u
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι E : Type*}

/-- A distance attained inside a nonidentity term is not an admissible
radius for the canonical expansion with open neighborhoods. In particular,
when the largest distance is attained, no smallest admissible positive
radius exists. -/
theorem attained_range_not_admissible [PseudoMetricSpace E] (K : LocalHamiltonian H ι)
    (p : Ω → E) {δ : ℝ} {i : ι} (hq : K.Q i ≠ 1) {x y : Ω} (hx : x ∈ K.support i)
    (hy : y ∈ K.support i) (hd : dist (p x) (p y) = δ) :
    ¬ (K.canonicalExpansion {x} ⊆ {z | ∃ w ∈ ({x} : Finset Ω), dist (p w) (p z) < δ}) := by
  intro h
  have hy' : y ∈ K.canonicalExpansion {x} :=
    Or.inr (Set.mem_iUnion₂.mpr ⟨i, ⟨hq, x, Finset.mem_singleton_self x, hx⟩, hy⟩)
  obtain ⟨w, hw, hlt⟩ := h hy'
  rw [Finset.mem_singleton.mp hw, hd] at hlt
  exact lt_irrefl _ hlt

end RangeDefinition
end ExtendibilityPaper.SectionTen

namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (f : HalfLipschitzPair n R)

/-- The range gap of `C` is twice the thickness. -/
theorem configuration_gap_two {a : ℝ} {x y : Ambient (n+1)}
    (hx : x ∈ (f.configuration a).C) (hxy : dist x y < 2*a) :
    y ∈ (f.configuration a).support := by
  by_contra hy
  change x ∈ f.interior \ (thickening a f.lowerSheet ∪ thickening a f.upperSheet) at hx
  rw [configuration, Configuration.fromRegions_support] at hy
  have hyI : y ∉ f.interior := fun h => hy (Or.inl (Or.inl h))
  have hmeet : ∃ z ∈ segment ℝ x y, z ∈ f.boundary := by
    by_contra hno
    have hsub : segment ℝ x y ⊆ f.boundaryᶜ := fun z hz hb => hno ⟨z, hz, hb⟩
    have hcomp := (convex_segment x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) hsub (right_mem_segment ℝ x y)
    apply hyI
    refine ⟨hsub (right_mem_segment ℝ x y), ?_⟩
    rw [← connectedComponentIn_eq hcomp]
    exact hx.1.2
  obtain ⟨z, hz, hzb⟩ := hmeet
  have hsum : dist x z + dist z y = dist x y := dist_add_dist_of_mem_segment hz
  have hxz : a ≤ dist x z := by
    by_contra h
    have h' := lt_of_not_ge h
    rcases hzb with hl | hu
    · exact hx.2 (Or.inl (mem_thickening_iff.mpr ⟨z, hl, h'⟩))
    · exact hx.2 (Or.inr (mem_thickening_iff.mpr ⟨z, hu, h'⟩))
  have hzy : a ≤ dist z y := by
    by_contra h
    have h' : dist y z < a := by rw [dist_comm]; exact lt_of_not_ge h
    rcases hzb with hl | hu
    · exact hy (Or.inl (Or.inr (mem_thickening_iff.mpr ⟨z, hl, h'⟩)))
    · exact hy (Or.inr (mem_thickening_iff.mpr ⟨z, hu, h'⟩))
  linarith

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The range gap of `C̃` for the smooth replacement is twice the thickness. -/
theorem configuration_gap_two {a : ℝ} {x y : Ambient d}
    (hx : x ∈ (F.configuration i a).C) (hxy : dist x y < 2*a) :
    y ∈ (F.configuration i a).support := by
  by_contra hy
  rw [configuration_C] at hx
  rw [configuration_support] at hy
  have hyI : y ∉ interior F.image := fun h => hy (Or.inl h)
  have hmeet : ∃ z ∈ segment ℝ x y, z ∈ frontier F.image := by
    by_contra hno
    have hcover : segment ℝ x y ⊆ interior F.image ∪ F.imageᶜ := by
      intro z hz
      by_cases hzi : z ∈ F.image
      · left
        by_contra hni
        exact hno ⟨z, hz, subset_closure hzi, hni⟩
      · exact Or.inr hzi
    have hdis : Disjoint (interior F.image) F.imageᶜ :=
      disjoint_left.mpr fun z hz hc => hc (interior_subset hz)
    have hsub := IsPreconnected.subset_left_of_subset_union isOpen_interior
      F.isClosed_image.isOpen_compl hdis hcover ⟨x, left_mem_segment ℝ x y, hx.1⟩
      (convex_segment x y).isPreconnected
    exact hyI (hsub (right_mem_segment ℝ x y))
  obtain ⟨z, hz, hzf⟩ := hmeet
  rw [← F.boundaryMap_range_eq_frontier] at hzf
  have hsum : dist x z + dist z y = dist x y := dist_add_dist_of_mem_segment hz
  have hxz : a ≤ dist x z := by
    by_contra h
    exact hx.2 (mem_thickening_iff.mpr ⟨z, hzf, lt_of_not_ge h⟩)
  have hzy : a ≤ dist z y := by
    by_contra h
    have h' : dist y z < a := by rw [dist_comm]; exact lt_of_not_ge h
    exact hy (Or.inr (mem_thickening_iff.mpr ⟨z, hzf, h'⟩))
  linarith

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.MicroRecipe

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

set_option maxHeartbeats 2000000

/-- **Theorem 10.16, literal form.** Let `(B̃, C̃, D̃, Ẽ) = λ(a, f)` and
`(B, C, D, E) = λ(r₀, f)` with `2a ≤ r₀`, so that `Ba_a(D̃Ẽ) ⊆ DE`, and let
`X = (D̃Ẽ)^{+(L+a)}`. Assume
1. `H_X` satisfies `((D̃Ẽ)^{+L}, a)`-LTQO;
2. `H_X` has a commuting spherical completion on `X` and one auxiliary site,
   with cap on the auxiliary site and `(D̃Ẽ)^{[L, L+a)}`, satisfying
   `((D̃Ẽ)^{[a,∞)}, (D̃Ẽ)^{[0,a)})`-LTQO;
3. `(D̃Ẽ)^{+L} ⊇ BCDE`, and nonidentity terms have diameter at most `r < 2a`.

Then every zero-energy state of `H_X` is `(B, C, D, E)`-extendible. -/
theorem manuscript_theorem_10_16 {a L r r₀ R : ℝ} (ha : 0 < a) (hr : r < 2*a)
    (hsize : 2*a ≤ r₀) (f : HalfLipschitzPair n R)
    (hL : (f.configuration r₀).support ⊆ thickening L (f.configuration a).discardedSide) :
    let g := f.configuration a
    let p := g.ambientConfiguration S (f.configuration_isBounded a)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := discarded_isBounded f a
    let X := radialSites S g.discardedSide hT
    let hsmall : p.D ∪ p.E ⊆ X a := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    let A := X (L+a)
    let K₀ := K.onWindow A
    let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
    ∃ hq : q.support ⊆ X L,
    ∀ [Finite {i // K.support i ⊆ A}],
    (∀ i, K₀.Q i ≠ 1 → ∀ x ∈ K₀.support i, ∀ y ∈ K₀.support i,
      dist (S.position x) (S.position y) ≤ r) →
    ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
      (c : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet (X L))),
    c.IsCommuting (LocalHamiltonian.adjoin K₀ Aux) → K₀.LTQO hGA →
    ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet (X L)))
      c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet A)
        (((isLift_liftSet (X a)).subset_iff (isLift_discarded p)).mpr hsmall)) →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (H := S.siteBasis) (hq.trans hGA) ρ) := by
  intro g p q hT X hsmall A K₀ hGA
  have hq : q.support ⊆ X L :=
    (f.configuration r₀).ambientConfiguration_support_subset S _ _ hL
  have hD : X a ⊆ q.D ∪ q.E := by
    intro i hi
    exact ((f.configuration r₀).mem_ambientConfiguration_discardedSide S _ i).mpr
      (hemisphere_discarded_collar f hsize ((S.mem_regionSites _ _ i).mp hi))
  refine ⟨hq, ?_⟩
  intro _ hdiam Aux _ _ c hc hi ho
  exact radial_window_ground_state_abstract S K ha hr g (f.configuration_isBounded a) hT
    (fun x hx y hxy => f.configuration_gap_two hx hxy) q hdiam Aux c hc hi ho
    ((f.configuration_stronger (show a ≤ r₀ by linarith)).ambientConfiguration S _ _) hq hD

/-- **Theorem 10.16 on the smooth replacement, with range `r < 2a`.** The
strong configuration is `λ(a, f̃)` with `2a ≤ c_sm r₀`, and `L ≥ 2R`. -/
theorem manuscript_theorem_10_16_replacement [NeZero n] {a r r₀ R L : ℝ}
    (ha : 0<a) (hr : r < 2*a) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R/2)
    (hsize : 2*a ≤ rawRecipeReplacementConstant n*r₀) (hL : 2*R ≤ L)
    (f : HalfLipschitzPair n R) (F : SmoothDiskEmbedding (n+1))
    (hF : IsSmoothReplacement F f r₀) :
    let g := F.configuration (Fin.last n) a
    let p := g.ambientConfiguration S (F.configuration_support_isBounded _ a)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let hT := F.discardedSide_isBounded (Fin.last n) a
    let X := radialSites S g.discardedSide hT
    let hsmall : p.D ∪ p.E ⊆ X a := fun i hi => (S.mem_regionSites _ _ i).mpr
      (Metric.self_subset_thickening ha _ ((g.mem_ambientConfiguration_discardedSide S _ i).mp hi))
    let A := X (L+a)
    let K₀ := K.onWindow A
    let hGA := radialSites_mono S hT (show L ≤ L+a by linarith)
    ∃ hq : q.support ⊆ X L,
    ∀ [Finite {i // K.support i ⊆ A}],
    (∀ i, K₀.Q i ≠ 1 → ∀ x ∈ K₀.support i, ∀ y ∈ K₀.support i,
      dist (S.position x) (S.position y) ≤ r) →
    ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
      (c : (LocalHamiltonian.adjoin K₀ Aux).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet (X L))),
    c.IsCommuting (LocalHamiltonian.adjoin K₀ Aux) → K₀.LTQO hGA →
    ((LocalHamiltonian.adjoin K₀ Aux).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet (X L)))
      c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet A)
        (((isLift_liftSet (X a)).subset_iff (isLift_discarded p)).mpr hsmall)) →
    ∀ (ρ : QState (Basis S.siteBasis A)), K₀.ZeroEnergy ρ →
      q.Extendible S.siteBasis (restrictState (H := S.siteBasis) (hq.trans hGA) ρ) := by
  intro g p q hT X hsmall A K₀ hGA
  have hstrong := hF.stronger a ha (by linarith)
  have hne : g.discardedSide.Nonempty := by
    change (F.configuration (Fin.last n) a).discardedSide.Nonempty
    rw [F.configuration_discardedSide]
    exact (F.upperPatch_nonempty _).mono (self_subset_thickening ha _)
  have hsupp := (uniform_large_window f hr₀ hrR hne hstrong.discarded_subset L hL).1
  have hq : q.support ⊆ X L :=
    (f.configuration r₀).ambientConfiguration_support_subset S _ _ hsupp
  have hD : X a ⊆ q.D ∪ q.E := by
    intro i hi
    refine ((f.configuration r₀).mem_ambientConfiguration_discardedSide S _ i).mpr ?_
    have h2 := (hF.stronger (a+a) (by linarith) (by linarith)).discarded_subset
    exact h2 (F.thickening_discardedSide_subset _ a a ((S.mem_regionSites _ _ i).mp hi))
  refine ⟨hq, ?_⟩
  intro _ hdiam Aux _ _ c hc hi ho
  exact radial_window_ground_state_abstract S K ha hr g (F.configuration_support_isBounded _ a)
    hT (fun x hx y hxy => F.configuration_gap_two _ hx hxy) q hdiam Aux c hc hi ho
    (hstrong.ambientConfiguration S _ _) hq hD

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.attained_range_not_admissible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_gap_two,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_gap_two,
      ``ExtendibilityPaper.SectionTen.manuscript_theorem_10_16,
      ``ExtendibilityPaper.SectionTen.manuscript_theorem_10_16_replacement] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
