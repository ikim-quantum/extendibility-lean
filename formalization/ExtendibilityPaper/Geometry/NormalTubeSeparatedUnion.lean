import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.NormalTubeMetric

/-!
# Reach and normal tubes of separated unions

Two components separated by at least twice the tube radius have disjoint
open tubes. On either tube the distance and nearest point are those of that
component. Consequently actual reach and injectivity of unit-normal tubes
pass to the union. Compactness and a separate disjointness assumption are
unnecessary for these conclusions; empty components are allowed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry

section Metric

variable {E : Type*} [MetricSpace E] {A B : Set E} {r : ℝ}

/-- Separation by `2r` keeps the two open radius-`r` tubes disjoint. -/
theorem disjoint_thickening_of_two_mul_le_dist
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) :
    Disjoint (thickening r A) (thickening r B) := by
  apply Set.disjoint_left.mpr
  intro x hxA hxB
  obtain ⟨a,ha,hxa⟩ := mem_thickening_iff.mp hxA
  obtain ⟨b,hb,hxb⟩ := mem_thickening_iff.mp hxB
  have htriangle := dist_triangle a x b
  rw [dist_comm a x] at htriangle
  have := hsep a ha b hb
  linarith

/-- Throughout the first tube, adjoining the separated second component does
not change the actual distance to the set. -/
theorem infDist_union_eq_left_of_separated
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) {x : E}
    (hx : x ∈ thickening r A) : infDist x (A ∪ B) = infDist x A := by
  obtain ⟨a,ha,_⟩ := mem_thickening_iff.mp hx
  have hne : A.Nonempty := ⟨a,ha⟩
  have hd : infDist x A < r := (mem_thickening_iff_infDist_lt hne).mp hx
  have hnot : x ∉ thickening r B :=
    fun hb => (Set.disjoint_left.mp (disjoint_thickening_of_two_mul_le_dist hsep)) hx hb
  apply le_antisymm (infDist_le_infDist_of_subset subset_union_left hne)
  apply (le_infDist (hne.mono subset_union_left)).mpr
  intro y hy
  rcases hy with hy | hy
  · exact infDist_le_dist_of_mem hy
  · have hfar : r ≤ dist x y := by
      by_contra hh
      exact hnot (mem_thickening_iff.mpr ⟨y,hy,lt_of_not_ge hh⟩)
    exact hd.le.trans hfar

theorem infDist_union_eq_right_of_separated
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) {x : E}
    (hx : x ∈ thickening r B) : infDist x (A ∪ B) = infDist x B := by
  rw [union_comm]
  exact infDist_union_eq_left_of_separated
    (fun b hb a ha => (hsep a ha b hb).trans_eq (dist_comm _ _)) hx

/-- The nearest points to the union in the first tube are exactly the nearest
points to the first component. This includes both their membership and distance. -/
theorem nearest_union_iff_left_of_separated
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) {x y : E}
    (hx : x ∈ thickening r A) :
    (y ∈ A ∪ B ∧ dist x y = infDist x (A ∪ B)) ↔
      (y ∈ A ∧ dist x y = infDist x A) := by
  rw [infDist_union_eq_left_of_separated hsep hx]
  constructor
  · rintro ⟨hy,hd⟩
    rcases hy with hy | hy
    · exact ⟨hy,hd⟩
    · obtain ⟨a,ha,_⟩ := mem_thickening_iff.mp hx
      have hlt : dist x y < r := hd.trans_lt
        ((mem_thickening_iff_infDist_lt ⟨a,ha⟩).mp hx)
      exact False.elim ((Set.disjoint_left.mp
        (disjoint_thickening_of_two_mul_le_dist hsep)) hx
        (mem_thickening_iff.mpr ⟨y,hy,hlt⟩))
  · rintro ⟨hy,hd⟩
    exact ⟨Or.inl hy,hd⟩

theorem nearest_union_iff_right_of_separated
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) {x y : E}
    (hx : x ∈ thickening r B) :
    (y ∈ A ∪ B ∧ dist x y = infDist x (A ∪ B)) ↔
      (y ∈ B ∧ dist x y = infDist x B) := by
  rw [union_comm]
  exact nearest_union_iff_left_of_separated
    (fun b hb a ha => (hsep a ha b hb).trans_eq (dist_comm _ _)) hx

/-- Genuine reach passes to a separated union. The radius may be arbitrary:
nonpositive-radius tubes are empty automatically. -/
theorem HasReach.union_of_separated (hA : HasReach A r) (hB : HasReach B r)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2*r ≤ dist a b) : HasReach (A ∪ B) r := by
  intro x hx
  rw [thickening_union] at hx
  rcases hx with hx | hx
  · obtain ⟨y,hy,hunique⟩ := hA x hx
    refine ⟨y,(nearest_union_iff_left_of_separated hsep hx).mpr hy,?_⟩
    intro z hz
    exact hunique z ((nearest_union_iff_left_of_separated hsep hx).mp hz)
  · obtain ⟨y,hy,hunique⟩ := hB x hx
    refine ⟨y,(nearest_union_iff_right_of_separated hsep hx).mpr hy,?_⟩
    intro z hz
    exact hunique z ((nearest_union_iff_right_of_separated hsep hx).mp hz)

end Metric

namespace NormalTube

variable {E N₀ N₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Separated boundary components have disjoint actual normal-strip images. -/
theorem disjoint_normalMap_images_of_separated
    (F₀ n₀ : N₀ → E) (F₁ n₁ : N₁ → E) {r : ℝ}
    (hn₀ : ∀ x, ‖n₀ x‖ = 1) (hn₁ : ∀ x, ‖n₁ x‖ = 1)
    (hsep : ∀ x y, 2*r ≤ dist (F₀ x) (F₁ y)) :
    Disjoint (normalMap F₀ n₀ '' (univ ×ˢ Ioo (-r) r))
      (normalMap F₁ n₁ '' (univ ×ˢ Ioo (-r) r)) := by
  have hd : Disjoint (thickening r (range F₀)) (thickening r (range F₁)) :=
    disjoint_thickening_of_two_mul_le_dist (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact hsep x y)
  apply hd.mono
  · rintro z ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩
    exact mem_thickening_iff.mpr ⟨F₀ x,⟨x,rfl⟩,
      (normalMap_dist F₀ n₀ hn₀ x t).trans_lt (abs_lt.mpr ht)⟩
  · rintro z ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩
    exact mem_thickening_iff.mpr ⟨F₁ x,⟨x,rfl⟩,
      (normalMap_dist F₁ n₁ hn₁ x t).trans_lt (abs_lt.mpr ht)⟩

/-- Componentwise normal-tube injection becomes global injection on the
literal sum of the source spaces. No source topology or compactness is needed. -/
theorem normalMap_sum_injOn_of_separated
    (F₀ n₀ : N₀ → E) (F₁ n₁ : N₁ → E) {r : ℝ}
    (hn₀ : ∀ x, ‖n₀ x‖ = 1) (hn₁ : ∀ x, ‖n₁ x‖ = 1)
    (hi₀ : InjOn (normalMap F₀ n₀) (univ ×ˢ Ioo (-r) r))
    (hi₁ : InjOn (normalMap F₁ n₁) (univ ×ˢ Ioo (-r) r))
    (hsep : ∀ x y, 2*r ≤ dist (F₀ x) (F₁ y)) :
    InjOn (normalMap (Sum.elim F₀ F₁) (Sum.elim n₀ n₁))
      (univ ×ˢ Ioo (-r) r) := by
  have hd := disjoint_normalMap_images_of_separated F₀ n₀ F₁ n₁ hn₀ hn₁ hsep
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hxy := hi₀ (x₁ := (x,t)) (x₂ := (y,s)) ⟨mem_univ _,ht⟩ ⟨mem_univ _,hs⟩ he
      exact congrArg (fun p : N₀ × ℝ => ((Sum.inl p.1 : N₀ ⊕ N₁),p.2)) hxy
    | inr y =>
      exact False.elim ((Set.disjoint_left.mp hd)
        ⟨(x,t),⟨mem_univ _,ht⟩,rfl⟩ ⟨(y,s),⟨mem_univ _,hs⟩,he.symm⟩)
  | inr x =>
    cases y with
    | inl y =>
      exact False.elim ((Set.disjoint_left.mp hd)
        ⟨(y,s),⟨mem_univ _,hs⟩,he.symm⟩ ⟨(x,t),⟨mem_univ _,ht⟩,rfl⟩)
    | inr y =>
      have hxy := hi₁ (x₁ := (x,t)) (x₂ := (y,s)) ⟨mem_univ _,ht⟩ ⟨mem_univ _,hs⟩ he
      exact congrArg (fun p : N₁ × ℝ => ((Sum.inr p.1 : N₀ ⊕ N₁),p.2)) hxy

end NormalTube

open Lean Elab Command in
run_cmd do
  for decl in #[``disjoint_thickening_of_two_mul_le_dist,
      ``infDist_union_eq_left_of_separated, ``infDist_union_eq_right_of_separated,
      ``nearest_union_iff_left_of_separated, ``nearest_union_iff_right_of_separated,
      ``HasReach.union_of_separated, ``NormalTube.disjoint_normalMap_images_of_separated,
      ``NormalTube.normalMap_sum_injOn_of_separated] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
