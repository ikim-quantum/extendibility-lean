import ExtendibilityPaper.Quantum.FiniteSystemTensor
import ExtendibilityPaper.Quantum.MarkovTensor
import ExtendibilityPaper.Quantum.LocalExtendibility

/-!
# Coordinate marginals

Every channel that only relabels, discards and regroups tensor coordinates is
determined by two pieces of data: the map `f` it induces on basis labels and
the relation `r` saying when two input labels agree on everything discarded.
Its matrix entries are

`(Φ M) y y' = ∑ (x, x'), [f x = y ∧ f x' = y' ∧ r x x'] M x x'`.

Reindexing, the partial trace, restriction to a subset of sites, tensoring
with a spectator on either side, and composition all preserve this form, with
explicit `f` and `r`. Two such channels with the same data are equal. This
turns an equation between two readouts into a comparison of label maps and of
the sets of discarded coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped BigOperators

namespace ExtendibilityPaper.SectionNine.StandardMerging
open FiniteSystem MarkovTensor

variable {X Y Z D : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]

open Classical in
/-- The value `a` when `P` holds and zero otherwise. -/
def ind (P : Prop) (a : ℂ) : ℂ := if P then a else 0

theorem ind_pos {P : Prop} (h : P) (a : ℂ) : ind P a = a := by
  simp [ind, h]

theorem ind_neg {P : Prop} (h : ¬P) (a : ℂ) : ind P a = 0 := by
  simp [ind, h]

theorem ind_congr {P Q : Prop} (h : P ↔ Q) (a : ℂ) : ind P a = ind Q a := by
  rw [propext h]

/-- `Φ` acts on matrix entries as the coordinate marginal with label map `f`
and discarded-coordinate relation `r`. -/
def IsMarginal (Φ : Operator X →ₗ[ℂ] Operator Y) (f : X → Y) (r : X → X → Prop) : Prop :=
  ∀ (M : Operator X) (y y' : Y),
    Φ M y y' = ∑ p : X × X, ind (f p.1 = y ∧ f p.2 = y' ∧ r p.1 p.2) (M p.1 p.2)

namespace IsMarginal

/-- The label map and the relation determine the linear map. -/
theorem unique {Φ Ψ : Operator X →ₗ[ℂ] Operator Y} {f : X → Y} {r : X → X → Prop}
    (hΦ : IsMarginal Φ f r) (hΨ : IsMarginal Ψ f r) : Φ = Ψ := by
  apply LinearMap.ext
  intro M
  ext y y'
  rw [hΦ M y y', hΨ M y y']

theorem congr {Φ : Operator X →ₗ[ℂ] Operator Y} {f f' : X → Y} {r r' : X → X → Prop}
    (hΦ : IsMarginal Φ f r) (hf : ∀ x, f x = f' x) (hr : ∀ x x', r x x' ↔ r' x x') :
    IsMarginal Φ f' r' := by
  intro M y y'
  rw [hΦ M y y']
  apply Finset.sum_congr rfl
  intro p _
  refine ind_congr ?_ _
  rw [hf p.1, hf p.2, hr p.1 p.2]

/-- Two coordinate marginals with pointwise equal label maps and equivalent
relations are the same linear map. -/
theorem eq_of {Φ Ψ : Operator X →ₗ[ℂ] Operator Y} {f f' : X → Y} {r r' : X → X → Prop}
    (hΦ : IsMarginal Φ f r) (hΨ : IsMarginal Ψ f' r') (hf : ∀ x, f x = f' x)
    (hr : ∀ x x', r x x' ↔ r' x x') : Φ = Ψ :=
  (hΦ.congr hf hr).unique hΨ

/-- Composition composes the label maps; two labels agree on everything
discarded when they agree on what the first map discards and their images
agree on what the second discards. -/
theorem comp {Ψ : Operator Y →ₗ[ℂ] Operator Z} {Φ : Operator X →ₗ[ℂ] Operator Y}
    {g : Y → Z} {f : X → Y} {r₂ : Y → Y → Prop} {r₁ : X → X → Prop}
    (hΨ : IsMarginal Ψ g r₂) (hΦ : IsMarginal Φ f r₁) :
    IsMarginal (Ψ.comp Φ) (fun x => g (f x)) (fun x x' => r₁ x x' ∧ r₂ (f x) (f x')) := by
  classical
  intro M z z'
  change Ψ (Φ M) z z' = _
  rw [hΨ (Φ M) z z']
  have step : ∀ q : Y × Y,
      ind (g q.1 = z ∧ g q.2 = z' ∧ r₂ q.1 q.2) ((Φ M) q.1 q.2) =
        ∑ p : X × X, ind ((g q.1 = z ∧ g q.2 = z' ∧ r₂ q.1 q.2) ∧
          (f p.1 = q.1 ∧ f p.2 = q.2 ∧ r₁ p.1 p.2)) (M p.1 p.2) := by
    intro q
    rw [hΦ M q.1 q.2]
    by_cases h : g q.1 = z ∧ g q.2 = z' ∧ r₂ q.1 q.2
    · rw [ind_pos h]
      apply Finset.sum_congr rfl
      intro p _
      exact ind_congr ⟨fun k => ⟨h,k⟩, fun k => k.2⟩ _
    · rw [ind_neg h]
      symm
      apply Finset.sum_eq_zero
      intro p _
      exact ind_neg (fun k => h k.1) _
  rw [Finset.sum_congr rfl fun q _ => step q, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (f p.1, f p.2)]
  · exact ind_congr ⟨fun h => ⟨h.1.1, h.1.2.1, h.2.2.2, h.1.2.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, rfl, rfl, h.2.2.1⟩⟩ _
  · intro q _ hq
    apply ind_neg
    rintro ⟨-, h1, h2, -⟩
    exact hq (Prod.ext h1.symm h2.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A spectator on the left. -/
theorem idTensor {Φ : Operator X →ₗ[ℂ] Operator Y} {f : X → Y} {r : X → X → Prop}
    (hΦ : IsMarginal Φ f r) :
    IsMarginal (idTensorMapLM (δ := D) Φ) (fun x => (x.1, f x.2)) (fun x x' => r x.2 x'.2) := by
  classical
  rintro M ⟨d,y⟩ ⟨d',y'⟩
  change Φ (bipartiteBlock M d d') y y' = _
  rw [hΦ]
  let ι : X × X → (D × X) × (D × X) := fun p => ((d,p.1),(d',p.2))
  have inj : Function.Injective ι := by
    intro a b h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).2).2
  have image : (∑ p : X × X,
      ind (f p.1 = y ∧ f p.2 = y' ∧ r p.1 p.2) (bipartiteBlock M d d' p.1 p.2)) =
      ∑ P ∈ Finset.univ.image ι,
        ind ((P.1.1, f P.1.2) = (d,y) ∧ (P.2.1, f P.2.2) = (d',y') ∧ r P.1.2 P.2.2)
          (M P.1 P.2) := by
    rw [Finset.sum_image fun a _ b _ h => inj h]
    apply Finset.sum_congr rfl
    intro p _
    exact ind_congr ⟨fun h => ⟨Prod.ext rfl h.1, Prod.ext rfl h.2.1, h.2.2⟩,
      fun h => ⟨(Prod.mk.inj h.1).2, (Prod.mk.inj h.2.1).2, h.2.2⟩⟩ _
  rw [image]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hP
  apply ind_neg
  rintro ⟨h1, h2, -⟩
  apply hP
  refine Finset.mem_image.mpr ⟨(P.1.2, P.2.2), Finset.mem_univ _, ?_⟩
  exact Prod.ext (Prod.ext (Prod.mk.inj h1).1.symm rfl) (Prod.ext (Prod.mk.inj h2).1.symm rfl)

/-- A spectator on the right. -/
theorem tensorId {Φ : Operator X →ₗ[ℂ] Operator Y} {f : X → Y} {r : X → X → Prop}
    (hΦ : IsMarginal Φ f r) :
    IsMarginal (tensorMapIdLM (δ := D) Φ) (fun x => (f x.1, x.2)) (fun x x' => r x.1 x'.1) := by
  classical
  rintro M ⟨y,d⟩ ⟨y',d'⟩
  change Φ (bipartiteSlice M d d') y y' = _
  rw [hΦ]
  let ι : X × X → (X × D) × (X × D) := fun p => ((p.1,d),(p.2,d'))
  have inj : Function.Injective ι := by
    intro a b h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have image : (∑ p : X × X,
      ind (f p.1 = y ∧ f p.2 = y' ∧ r p.1 p.2) (bipartiteSlice M d d' p.1 p.2)) =
      ∑ P ∈ Finset.univ.image ι,
        ind ((f P.1.1, P.1.2) = (y,d) ∧ (f P.2.1, P.2.2) = (y',d') ∧ r P.1.1 P.2.1)
          (M P.1 P.2) := by
    rw [Finset.sum_image fun a _ b _ h => inj h]
    apply Finset.sum_congr rfl
    intro p _
    exact ind_congr ⟨fun h => ⟨Prod.ext h.1 rfl, Prod.ext h.2.1 rfl, h.2.2⟩,
      fun h => ⟨(Prod.mk.inj h.1).1, (Prod.mk.inj h.2.1).1, h.2.2⟩⟩ _
  rw [image]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hP
  apply ind_neg
  rintro ⟨h1, h2, -⟩
  apply hP
  refine Finset.mem_image.mpr ⟨(P.1.1, P.2.1), Finset.mem_univ _, ?_⟩
  exact Prod.ext (Prod.ext rfl (Prod.mk.inj h1).2.symm) (Prod.ext rfl (Prod.mk.inj h2).2.symm)

end IsMarginal

/-- Reindexing discards nothing. -/
theorem isMarginal_reindex (e : X ≃ Y) :
    IsMarginal (QChannel.reindex e).toLinearMap e (fun _ _ => True) := by
  classical
  intro M y y'
  rw [Finset.sum_eq_single (e.symm y, e.symm y')]
  · rw [ind_pos ⟨e.apply_symm_apply y, e.apply_symm_apply y', trivial⟩]
    rfl
  · intro p _ hp
    apply ind_neg
    rintro ⟨h1, h2, -⟩
    exact hp (Prod.ext (by rw [← h1, e.symm_apply_apply]) (by rw [← h2, e.symm_apply_apply]))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The partial trace over the second factor. -/
theorem isMarginal_traceRight :
    IsMarginal (QChannel.traceRight X Z).toLinearMap Prod.fst (fun x x' => x.2 = x'.2) := by
  classical
  intro M y y'
  change ∑ k : Z, M (y,k) (y',k) =
    ∑ p : (X × Z) × (X × Z), ind (p.1.1 = y ∧ p.2.1 = y' ∧ p.1.2 = p.2.2) (M p.1 p.2)
  let ι : Z → (X × Z) × (X × Z) := fun k => ((y,k),(y',k))
  have image : ∑ k : Z, M (y,k) (y',k) = ∑ p ∈ Finset.univ.image ι,
      ind (p.1.1 = y ∧ p.2.1 = y' ∧ p.1.2 = p.2.2) (M p.1 p.2) := by
    rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj (Prod.mk.inj h).1).2]
    apply Finset.sum_congr rfl
    intro k _
    exact (ind_pos ⟨rfl, rfl, rfl⟩ _).symm
  rw [image]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  apply ind_neg
  rintro ⟨h1, h2, h3⟩
  apply hp
  refine Finset.mem_image.mpr ⟨p.1.2, Finset.mem_univ _, ?_⟩
  exact Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm h3)

/-- The partial trace over the first factor. -/
theorem isMarginal_traceLeft :
    IsMarginal (QChannel.traceLeft X Z).toLinearMap Prod.snd (fun x x' => x.1 = x'.1) :=
  ((isMarginal_traceRight (X := Z) (Z := X)).comp (isMarginal_reindex (Equiv.prodComm X Z))).congr
    (fun _ => rfl) (fun _ _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)

theorem isMarginal_ancilla {Φ : QChannel X Y} {f : X → Y} {r : X → X → Prop}
    (hΦ : IsMarginal Φ.toLinearMap f r) :
    IsMarginal (Φ.ancilla D).toLinearMap (fun x => (x.1, f x.2)) (fun x x' => r x.2 x'.2) :=
  hΦ.idTensor

theorem isMarginal_amplifyLeft {Φ : QChannel X Y} {f : X → Y} {r : X → X → Prop}
    (hΦ : IsMarginal Φ.toLinearMap f r) :
    IsMarginal (amplifyLeft (C := D) Φ).toLinearMap (fun x => (f x.1, x.2))
      (fun x x' => r x.1 x'.1) :=
  hΦ.tensorId

theorem isMarginal_comp {Ψ : QChannel Y Z} {Φ : QChannel X Y}
    {g : Y → Z} {f : X → Y} {r₂ : Y → Y → Prop} {r₁ : X → X → Prop}
    (hΨ : IsMarginal Ψ.toLinearMap g r₂) (hΦ : IsMarginal Φ.toLinearMap f r₁) :
    IsMarginal (Ψ.comp Φ).toLinearMap (fun x => g (f x))
      (fun x x' => r₁ x x' ∧ r₂ (f x) (f x')) :=
  hΨ.comp hΦ

section Sites
variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {s t : Finset Ω}

/-- Restriction to a subset of sites keeps the coordinates there and discards
the others. -/
theorem isMarginal_restriction (h : t ⊆ s) :
    IsMarginal (restriction (H := H) h).toLinearMap (fun x i => x ⟨i.1, h i.2⟩)
      (fun x x' => ∀ i : s, i.1 ∉ t → x i = x' i) :=
  ((isMarginal_traceRight (X := Basis H t) (Z := Basis H (s \ t))).comp
      (isMarginal_reindex (split h))).congr (fun _ => rfl)
    (fun _ _ => ⟨fun k i hi => congrFun k.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩,
      fun k => ⟨trivial, funext fun i =>
        k ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ (Finset.mem_sdiff.mp i.2).2⟩⟩)

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionSplit_symm_left (h : Disjoint s t) (a : Basis H s) (c : Basis H t) {i : Ω}
    (hi : i ∈ s) (hu : i ∈ s ∪ t) : (unionSplit h).symm (a,c) ⟨i,hu⟩ = a ⟨i,hi⟩ := by
  simp [unionSplit, hi]

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionSplit_symm_right' (h : Disjoint s t) (a : Basis H s) (c : Basis H t) {i : Ω}
    (hi : i ∈ t) (hu : i ∈ s ∪ t) : (unionSplit h).symm (a,c) ⟨i,hu⟩ = c ⟨i,hi⟩ := by
  have hs : i ∉ s := fun k => Finset.disjoint_left.mp h k hi
  simp [unionSplit, hs]

end Sites

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.IsMarginal.eq_of,
      ``ExtendibilityPaper.SectionNine.StandardMerging.IsMarginal.comp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.IsMarginal.idTensor,
      ``ExtendibilityPaper.SectionNine.StandardMerging.IsMarginal.tensorId,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_reindex,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_traceRight,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_traceLeft,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_restriction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
