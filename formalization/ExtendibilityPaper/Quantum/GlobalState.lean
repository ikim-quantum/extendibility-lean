import ExtendibilityPaper.Quantum.FiniteSystem
import Lean.Util.CollectAxioms

/-!
# Infinite states assembled from unique finite witnesses

A global state is a compatible family of actual finite density matrices.
The assembly theorem starts with cofinally many admitted finite regions,
nonempty unique constrained states on those regions, and heredity between
admitted regions. It derives independence of the enclosing region using a
common larger admitted witness. No infinite Hilbert space is postulated.
The geometric task of producing these witnesses remains separate.
-/

noncomputable section

namespace ExtendibilityPaper

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- An infinite-system state specified by all its finite density matrices. -/
structure GlobalState where
  state : ∀ s : Finset Ω, QState (Basis H s)
  consistent : ∀ {s t : Finset Ω} (h : t ⊆ s), restrictState h (state s) = state t

namespace GlobalState

variable {H}

@[ext] theorem ext {σ τ : GlobalState H} (h : ∀ s, σ.state s = τ.state s) : σ = τ := by
  cases σ with
  | mk σ hσ =>
    cases τ with
    | mk τ hτ =>
      have he : σ = τ := funext h
      subst τ
      rfl

end GlobalState

/-- Sufficient *finite* witness hypotheses. Heredity is required only when
both regions are admitted; no state on a non-admitted region is supplied. -/
structure CofinalWitnesses where
  admitted : Finset Ω → Prop
  constraint : ∀ s : Finset Ω, QState (Basis H s) → Prop
  cofinal : ∀ t : Finset Ω, ∃ s, admitted s ∧ t ⊆ s
  exists_unique : ∀ s, admitted s → ∃! ρ, constraint s ρ
  hereditary : ∀ {s t : Finset Ω}, admitted s → admitted t →
    ∀ (h : t ⊆ s) (ρ : QState (Basis H s)),
      constraint s ρ → constraint t (restrictState h ρ)

namespace CofinalWitnesses

variable {H} (W : CofinalWitnesses H)

/-- Choose an enclosing region, before defining any global marginals. -/
def enclosure (t : Finset Ω) : Finset Ω := (W.cofinal t).choose

theorem enclosure_admitted (t : Finset Ω) : W.admitted (W.enclosure t) :=
  (W.cofinal t).choose_spec.1

theorem subset_enclosure (t : Finset Ω) : t ⊆ W.enclosure t :=
  (W.cofinal t).choose_spec.2

/-- A chosen actual positive normalized witness, on an admitted region. -/
def witness (s : Finset Ω) (hs : W.admitted s) : QState (Basis H s) :=
  (W.exists_unique s hs).exists.choose

theorem witness_constraint (s : Finset Ω) (hs : W.admitted s) :
    W.constraint s (W.witness s hs) := (W.exists_unique s hs).exists.choose_spec

theorem witness_unique {s : Finset Ω} (hs : W.admitted s)
    (ρ : QState (Basis H s)) (hρ : W.constraint s ρ) : ρ = W.witness s hs := by
  obtain ⟨τ, hτ, hu⟩ := W.exists_unique s hs
  exact (hu ρ hρ).trans (hu (W.witness s hs) (W.witness_constraint s hs)).symm

/-- Restrictions between admitted regions agree, by the finite uniqueness theorem. -/
theorem restrict_witness {s t : Finset Ω} (hs : W.admitted s) (ht : W.admitted t)
    (h : t ⊆ s) : restrictState h (W.witness s hs) = W.witness t ht :=
  W.witness_unique ht _ (W.hereditary hs ht h _ (W.witness_constraint s hs))

/-- A common enclosing witness makes arbitrary finite marginals independent
of the choice of admitted host. The target need not itself be admitted. -/
theorem restriction_independent {s t u : Finset Ω}
    (hs : W.admitted s) (ht : W.admitted t) (hus : u ⊆ s) (hut : u ⊆ t) :
    restrictState hus (W.witness s hs) = restrictState hut (W.witness t ht) := by
  let v := W.enclosure (s ∪ t)
  have hv : W.admitted v := W.enclosure_admitted _
  have hsv : s ⊆ v := Finset.subset_union_left.trans (W.subset_enclosure _)
  have htv : t ⊆ v := Finset.subset_union_right.trans (W.subset_enclosure _)
  rw [← W.restrict_witness hv hs hsv, ← W.restrict_witness hv ht htv]
  simp only [restrictState_trans]

/-- Define a marginal using one finite enclosing witness. -/
def marginal (t : Finset Ω) : QState (Basis H t) :=
  restrictState (W.subset_enclosure t)
    (W.witness (W.enclosure t) (W.enclosure_admitted t))

theorem marginal_eq_restriction {s t : Finset Ω} (hs : W.admitted s) (h : t ⊆ s) :
    W.marginal t = restrictState h (W.witness s hs) :=
  W.restriction_independent (W.enclosure_admitted t) hs (W.subset_enclosure t) h

/-- Compatibility is derived, not assumed in the finite input package. -/
theorem marginal_consistent {s t : Finset Ω} (h : t ⊆ s) :
    restrictState h (W.marginal s) = W.marginal t := by
  rw [W.marginal_eq_restriction (W.enclosure_admitted s) (h.trans (W.subset_enclosure s))]
  exact restrictState_trans _ _ _

/-- Assemble the infinite-system state from finite witnesses. -/
def toGlobalState : GlobalState H where
  state := W.marginal
  consistent := W.marginal_consistent

theorem marginal_admitted {s : Finset Ω} (hs : W.admitted s) :
    W.marginal s = W.witness s hs := by
  simpa using W.marginal_eq_restriction hs (Finset.Subset.refl s)

theorem toGlobalState_constraint {s : Finset Ω} (hs : W.admitted s) :
    W.constraint s (W.toGlobalState.state s) := by
  change W.constraint s (W.marginal s)
  rw [W.marginal_admitted hs]
  exact W.witness_constraint s hs

/-- Every constrained finite witness has the assembled marginal on every
smaller target, even if that target is not admitted. -/
theorem marginal_eq_of_witness {s t : Finset Ω} (hs : W.admitted s) (h : t ⊆ s)
    (ρ : QState (Basis H s)) (hρ : W.constraint s ρ) :
    W.toGlobalState.state t = restrictState h ρ := by
  rw [W.witness_unique hs ρ hρ]
  exact W.marginal_eq_restriction hs h

/-- The cofinal constraints determine the entire global state uniquely. -/
theorem global_unique (σ : GlobalState H)
    (hσ : ∀ s, W.admitted s → W.constraint s (σ.state s)) :
    σ = W.toGlobalState := by
  apply GlobalState.ext
  intro t
  have hs := W.enclosure_admitted t
  rw [← σ.consistent (W.subset_enclosure t),
    W.witness_unique hs _ (hσ _ hs)]
  rfl

theorem exists_unique_global :
    ∃! σ : GlobalState H, ∀ s, W.admitted s → W.constraint s (σ.state s) := by
  refine ⟨W.toGlobalState, ?_, ?_⟩
  · intro s hs
    exact W.toGlobalState_constraint hs
  · intro σ hσ
    exact W.global_unique σ hσ

end CofinalWitnesses

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.CofinalWitnesses.restriction_independent,
      ``ExtendibilityPaper.CofinalWitnesses.toGlobalState,
      ``ExtendibilityPaper.CofinalWitnesses.exists_unique_global] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
