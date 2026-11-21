import ExtendibilityPaper.SectionNine.HairpinPhysicalShortening

/-! # Reading the hairpin construction in the original physical frame

Reflection preserves the uniform local dimension bound. Reflecting the
positions twice restores the original system and its original state on
exactly the same site labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.SectionNine.Hairpin
universe u
variable {d : ℕ} (H : AmbientSpinSystem.{0,u} (Ambient d))

theorem reflected_dimension_bound {r : ℝ} {D : ℕ}
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x r) isBounded_ball)≤D) :
    ∀ x,Fintype.card ((reflectedSystem H).RegionBasis (ball x r) isBounded_ball)≤D := by
  intro x
  have sites : (reflectedSystem H).regionSites (ball x r) isBounded_ball =
      H.regionSites (ball (-x) r) isBounded_ball := by
    ext i
    exact ((reflectedSystem H).mem_regionSites _ _ i).trans (Iff.trans (by
      change dist (-H.position i) x<r ↔ dist (H.position i) (-x)<r
      rw [←dist_neg_neg (-H.position i) x,neg_neg]) (H.mem_regionSites _ _ i).symm)
  let card (sites : Finset H.Site) := Fintype.card (FiniteSystem.Basis H.siteBasis sites)
  exact (congrArg card sites).le.trans (dim (-x))

theorem return_from_double_reflection (g : GlobalState H.siteBasis)
    (P : ∀ A : AmbientSpinSystem.{0,u} (Ambient d), GlobalState A.siteBasis → Prop)
    (h : P (reflectedSystem (reflectedSystem H)) g) : P H g := by
  cases H with
  | mk I pos dim hd finite =>
    let dbl (i : I) := -(-(pos i))
    have eq : dbl=pos := funext fun i => neg_neg (pos i)
    let read (q : I → Ambient d) := ∀ fin : ∀ K : Set (Ambient d), IsCompact K → {i | q i∈K}.Finite,
      P ⟨I,q,dim,hd,fin⟩ g
    have given : read dbl := fun _ => h
    exact ((congrArg read eq).mp given) finite

end ExtendibilityPaper.SectionNine.Hairpin
#print axioms ExtendibilityPaper.SectionNine.Hairpin.return_from_double_reflection
