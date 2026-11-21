import ExtendibilityPaper.Geometry.DoubledCompactSourceDescend

/-!
# Separating the two actual flaps makes the descended map injective

Each native motion is injective and fixes the exterior of a set containing
the possible duplicated points. Disjoint moved flap images then remove all
cross-copy collisions; genuine shared points remain identified.
-/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E Y : Type*} [MetricSpace E] [TopologicalSpace Y]
variable {A B G K : Set E}

omit [TopologicalSpace Y] in
theorem injective_descend {fA : A → Y} {fB : B → Y}
    (hcompat : ∀ x y, left A B G x=right A B G y → fA x=fB y)
    (hinjA : Function.Injective fA) (hinjB : Function.Injective fB)
    (hcross : ∀ x y, fA x=fB y → left A B G x=right A B G y) :
    Function.Injective (descend (G := G) fA fB) := by
  intro x y hxy
  rcases exists_copy x with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
    rcases exists_copy y with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · rw [descend_left fA fB hcompat,descend_left fA fB hcompat] at hxy
    exact congrArg (left A B G) (hinjA hxy)
  · rw [descend_left fA fB hcompat,descend_right fA fB hcompat] at hxy
    exact hcross u v hxy
  · rw [descend_right fA fB hcompat,descend_left fA fB hcompat] at hxy
    exact (hcross v u hxy.symm).symm
  · rw [descend_right fA fB hcompat,descend_right fA fB hcompat] at hxy
    exact congrArg (right A B G) (hinjB hxy)

/-- Motions fixed off the duplication region agree on actual shared points. -/
theorem separatedMotion_compatible (hG : IsClosed G) (hne : G.Nonempty)
    (hGK : Disjoint G K) (f g : E → E)
    (hfixf : ∀ x∉K, f x=x) (hfixg : ∀ x∉K, g x=x)
    (x : A) (y : B) (hxy : left A B G x=right A B G y) : f x.val=g y.val := by
  obtain ⟨he,hmem⟩ := (left_eq_right_iff hG hne x y).mp hxy
  have hx : x.val∉K := fun h => Set.disjoint_left.mp hGK hmem h
  rw [hfixf _ hx,←he,hfixg _ hx]

/-- The only remaining equalities after flap separation are genuine shared points. -/
theorem separatedMotion_cross (hG : IsClosed G) (hne : G.Nonempty)
    (houtside : A∩B∩Kᶜ⊆G) (f g : E → E)
    (hinjf : Function.Injective f) (hinjg : Function.Injective g)
    (hfixf : ∀ x∉K, f x=x) (hfixg : ∀ x∉K, g x=x)
    (hsep : Disjoint (f '' (A∩K)) (g '' (B∩K)))
    (x : A) (y : B) (hxy : f x.val=g y.val) :
    left A B G x=right A B G y := by
  by_cases hx : x.val∈K
  · by_cases hy : y.val∈K
    · exact False.elim (Set.disjoint_left.mp hsep ⟨x.val,⟨x.property,hx⟩,rfl⟩
        ⟨y.val,⟨y.property,hy⟩,hxy.symm⟩)
    · have he : x.val=y.val := hinjf (hxy.trans ((hfixg _ hy).trans (hfixf _ hy).symm))
      exact False.elim (hy (he ▸ hx))
  · have he : x.val=y.val :=
      hinjg ((hfixg _ hx).trans ((hfixf _ hx).symm.trans hxy))
    apply (left_eq_right_iff hG hne x y).mpr
    exact ⟨he,houtside ⟨⟨x.property,he ▸ y.property⟩,hx⟩⟩

/-- A concrete pair of separated native motions gives an embedding of the
original double at the level of source injectivity. -/
theorem injective_descend_of_separatedMotion (hG : IsClosed G) (hne : G.Nonempty)
    (hGK : Disjoint G K) (houtside : A∩B∩Kᶜ⊆G) (f g : E → E)
    (hinjf : Function.Injective f) (hinjg : Function.Injective g)
    (hfixf : ∀ x∉K, f x=x) (hfixg : ∀ x∉K, g x=x)
    (hsep : Disjoint (f '' (A∩K)) (g '' (B∩K))) :
    Function.Injective (descend (G := G) (fun x : A => f x.val) (fun x : B => g x.val)) := by
  apply injective_descend (separatedMotion_compatible hG hne hGK f g hfixf hfixg)
  · intro x y h
    exact Subtype.ext (hinjf h)
  · intro x y h
    exact Subtype.ext (hinjg h)
  · exact separatedMotion_cross hG hne houtside f g hinjf hinjg hfixf hfixg hsep

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.injective_descend,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.separatedMotion_compatible,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.separatedMotion_cross,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.injective_descend_of_separatedMotion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
