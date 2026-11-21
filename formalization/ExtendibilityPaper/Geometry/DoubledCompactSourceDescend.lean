import ExtendibilityPaper.Geometry.DoubledSourceLocal

/-! Continuous descent from the two actual compact native copies of a
labeled double. The only compatibility is equality on genuinely identified
source points; physical overlap by itself is not identified. -/

noncomputable section
open Set Topology
namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E Y : Type*} [MetricSpace E] [TopologicalSpace Y]
variable {A B G : Set E}

/-- The two native copies cover the literal carrier. -/
def copyCover (A B G : Set E) : A ⊕ B → Source A B G :=
  Sum.elim (left A B G) (right A B G)

theorem copyCover_surjective : Function.Surjective (copyCover A B G) := by
  intro z
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨Sum.inl x,rfl⟩
  · exact ⟨Sum.inr y,rfl⟩

theorem continuous_copyCover : Continuous (copyCover A B G) :=
  (continuous_left A B G).sumElim (continuous_right A B G)

theorem copyCover_isQuotientMap (hA : IsCompact A) (hB : IsCompact B) :
    IsQuotientMap (copyCover A B G) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact .of_surjective_continuous copyCover_surjective continuous_copyCover

/-- Descend actual functions on native copies. Its computation laws below
require and use exact source compatibility. -/
def descend (fA : A → Y) (fB : B → Y) (z : Source A B G) : Y :=
  Sum.elim fA fB (Function.surjInv copyCover_surjective z)

omit [TopologicalSpace Y] in
theorem descend_copyCover (fA : A → Y) (fB : B → Y)
    (h : ∀ x y, left A B G x = right A B G y → fA x = fB y)
    (z : A ⊕ B) : descend fA fB (copyCover A B G z) = Sum.elim fA fB z := by
  have hc : ∀ p q : A ⊕ B, copyCover A B G p = copyCover A B G q →
      Sum.elim fA fB p = Sum.elim fA fB q := by
    rintro (x | x) (y | y) he
    · exact congrArg fA (left_injective A B G he)
    · exact h x y he
    · exact (h y x he.symm).symm
    · exact congrArg fB (right_injective A B G he)
  exact hc _ z (Function.rightInverse_surjInv copyCover_surjective _)

omit [TopologicalSpace Y] in
@[simp] theorem descend_left (fA : A → Y) (fB : B → Y)
    (h : ∀ x y, left A B G x = right A B G y → fA x = fB y) (x : A) :
    descend fA fB (left A B G x) = fA x := descend_copyCover fA fB h (Sum.inl x)

omit [TopologicalSpace Y] in
@[simp] theorem descend_right (fA : A → Y) (fB : B → Y)
    (h : ∀ x y, left A B G x = right A B G y → fA x = fB y) (x : B) :
    descend fA fB (right A B G x) = fB x := descend_copyCover fA fB h (Sum.inr x)

theorem continuous_descend (hA : IsCompact A) (hB : IsCompact B)
    {fA : A → Y} {fB : B → Y} (hfA : Continuous fA) (hfB : Continuous fB)
    (h : ∀ x y, left A B G x = right A B G y → fA x = fB y) :
    Continuous (descend (G := G) fA fB) := by
  apply (copyCover_isQuotientMap (G := G) hA hB).continuous_iff.mpr
  exact (hfA.sumElim hfB).congr (fun z => (descend_copyCover fA fB h z).symm)

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.DoubledCompactSource.copyCover_isQuotientMap,
    ``ExtendibilityPaper.Geometry.DoubledCompactSource.descend_left,
    ``ExtendibilityPaper.Geometry.DoubledCompactSource.descend_right,
    ``ExtendibilityPaper.Geometry.DoubledCompactSource.continuous_descend] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
