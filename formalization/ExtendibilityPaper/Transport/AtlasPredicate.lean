import ExtendibilityPaper.Transport.AtlasPullback

/-! Local preservation of a fiber predicate propagates through the original
atlas path action. The predicate may depend on a separate family parameter,
and fibers may be empty. Neither a global section nor new channels are chosen.
-/
noncomputable section
namespace ExtendibilityPaper.Transport.AtlasTransport
universe u v w uY
variable {X : Type u} [TopologicalSpace X] {F : X→Type v} {ι : Type w}
variable (L : AtlasTransport X F ι) (P : ∀ x, F x→Prop)

/-- Some open comparison germ at each point carries the specified property.
The reverse implication follows from applying the same law in reverse. -/
def LocallyPreservesPredicate : Prop :=
  ∀ x, ∃ c, ∃ V : Set X, IsOpen V ∧ x∈V ∧ ∃ hV : V⊆L.domain c,
    ∀ y z (hy : y∈V) (hz : z∈V) (ρ : F y),
      P y ρ → P z (L.identify c (hV hy) (hV hz) ρ)

theorem locallyPreservesReadout_of_predicate
    (hlocal : L.LocallyPreservesPredicate P) : L.LocallyPreservesReadout P := by
  intro x
  obtain ⟨c,V,hVo,hx,hV,hpres⟩ := hlocal x
  refine ⟨c,V,hVo,hx,hV,?_⟩
  intro y z hy hz ρ
  apply propext
  constructor
  · intro h
    have hback := hpres z y hz hy (L.identify c (hV hy) (hV hz) ρ) h
    rw [←L.identify_reverse c (hV hy) (hV hz),Equiv.symm_apply_apply] at hback
    exact hback
  · exact hpres y z hy hz ρ

/-- This is the existing subdivision-independent path action. -/
theorem pathAction_predicate_iff (hlocal : L.LocallyPreservesPredicate P)
    {a b : X} (p : Path a b) (ρ : F a) :
    P b (L.pathAction p ρ) ↔ P a ρ := by
  rw [L.pathAction_preserves_readout P (L.locallyPreservesReadout_of_predicate P hlocal) p ρ]

theorem pathAction_preserves_predicate (hlocal : L.LocallyPreservesPredicate P)
    {a b : X} (p : Path a b) (ρ : F a) (hρ : P a ρ) :
    P b (L.pathAction p ρ) :=
  (L.pathAction_predicate_iff P hlocal p ρ).mpr hρ

variable {Y : Type uY} [TopologicalSpace Y]

/-- A property indexed by a moving family is preserved by the original
ambient transport. It need not be a function of the ambient point alone. -/
theorem imagePath_predicate_iff (f : Y→X) (hf : Continuous f)
    (P : ∀ y, F (f y)→Prop)
    (hlocal : (L.pullback f hf).LocallyPreservesPredicate P)
    {a b : Y} (p : Path a b) (ρ : F (f a)) :
    P b (L.pathAction (p.map hf) ρ) ↔ P a ρ := by
  rw [←L.pullback_pathAction f hf p]
  exact (L.pullback f hf).pathAction_predicate_iff P hlocal p ρ

theorem imagePath_preserves_predicate (f : Y→X) (hf : Continuous f)
    (P : ∀ y, F (f y)→Prop)
    (hlocal : (L.pullback f hf).LocallyPreservesPredicate P)
    {a b : Y} (p : Path a b) (ρ : F (f a)) (hρ : P a ρ) :
    P b (L.pathAction (p.map hf) ρ) :=
  (L.imagePath_predicate_iff f hf P hlocal p ρ).mpr hρ

end ExtendibilityPaper.Transport.AtlasTransport
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Transport.AtlasTransport.LocallyPreservesPredicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.locallyPreservesReadout_of_predicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_predicate_iff,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_preserves_predicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.imagePath_predicate_iff,
      ``ExtendibilityPaper.Transport.AtlasTransport.imagePath_preserves_predicate] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
