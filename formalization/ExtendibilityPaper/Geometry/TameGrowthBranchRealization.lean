import ExtendibilityPaper.Geometry.TameGrowthSourceGate

/-!
# Exact realization on the chosen source branch

A physical image and a right inverse on one ball determine the original
source gate, provided its complete support lies on that branch. All three
gate sets are recovered, without any global injectivity of the immersion.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {P E : Type*}

/-- The physical map is injective on the range of any actual section. -/
theorem injOn_range_section {V : Set E} (physical : P → E) (lift : V → P)
    (hsection : ∀ x, physical (lift x) = x.val) :
    Set.InjOn physical (Set.range lift) := by
  rintro p ⟨x,rfl⟩ q ⟨y,rfl⟩ h
  have hxy : x = y := Subtype.ext (by simpa only [hsection] using h)
  exact congrArg lift hxy

/-- Any subset of a selected branch is recovered from its physical image. -/
theorem eq_range_inter_preimage_image {V : Set E} (physical : P → E) (lift : V → P)
    (hsection : ∀ x, physical (lift x) = x.val)
    {S : Set P} (hS : S ⊆ Set.range lift) :
    S = Set.range lift ∩ physical ⁻¹' (physical '' S) := by
  ext p
  constructor
  · intro hp
    exact ⟨hS hp,p,hp,rfl⟩
  · rintro ⟨hp,q,hq,hqp⟩
    have hqp' : q = p := injOn_range_section physical lift hsection (hS hq) hp hqp
    exact hqp' ▸ hq

namespace Gate

/-- Exact branch-restricted support, input, and output of a source gate. -/
theorem sets_eq_branch_preimage {V : Set E} (physical : P → E) (lift : V → P)
    (hsection : ∀ x, physical (lift x) = x.val)
    {g : Gate P} {q : Gate E} (hsupport : g.support ⊆ Set.range lift)
    (himage : g.image physical = q) :
    g.support = Set.range lift ∩ physical ⁻¹' q.support ∧
    g.input = Set.range lift ∩ physical ⁻¹' q.input ∧
    g.output = Set.range lift ∩ physical ⁻¹' q.output := by
  subst q
  exact ⟨eq_range_inter_preimage_image physical lift hsection hsupport,
    eq_range_inter_preimage_image physical lift hsection (g.input_subset.trans hsupport),
    eq_range_inter_preimage_image physical lift hsection (g.output_subset.trans hsupport)⟩

end Gate
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.injOn_range_section,
      ``ExtendibilityPaper.Geometry.eq_range_inter_preimage_image,
      ``ExtendibilityPaper.Geometry.Gate.sets_eq_branch_preimage] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
