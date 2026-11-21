import ExtendibilityPaper.Quantum.MarkovGluingTypes

/-!
# Boundary gluing: the purely quantum core

Quantum core of `thm:boundary_gluing` and `cor:boundary_gluing_rel`
(`main.tex`, Section "Boundary gluing"),
resting on `lem:merging_lemma`.

With `B = N₁^{[-r₁,0)}` and `C = N₁^{[0,r₁)}`, states `ρ` on `ABC` and `ρ'` on `BCD`
(here `σ`) with equal joint `BC` marginal and `I(A:C|B)_ρ = I(B:D|C)_σ = 0` glue to
`τ` on `ABCD` with `τ_ABC = ρ`, `τ_BCD = σ`, `I(A:CD|B)_τ = I(AB:D|C)_τ = 0`, and
* `τ = (id_{AB} ⊗ Φ)(ρ)` where `Φ : C → CD` is the right Petz recovery of `σ`
  (chosen before `A` and `ρ`, so independent of every compatible left parent);
* `τ = (Φ' ⊗ id_{CD})(σ)` where `Φ' : B → AB` is the left Petz recovery of `ρ`
  (chosen before `D` and `σ`).
The relative version (the abstract system `P` adjoined to `A`) is the same statement
with `A` replaced by `P × A`; the recovery channel is literally the same one.
-/

noncomputable section

namespace ExtendibilityPaper.MarkovGluing

open MarkovTensor Matrix

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Gluing with the explicit Petz recovery channels of both parents. -/
theorem gluing_petz
    (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (hoverlap : (marginalBC ρ).val = (marginalAB σ).val)
    (hρ : conditionalMutualInfo ρ = 0) (hσ : conditionalMutualInfo σ = 0) :
    retainABCChannelTypes.mapState (gluedStateTypes (rightRecovery σ) ρ) = ρ ∧
    discardLeftChannel.mapState (gluedStateTypes (rightRecovery σ) ρ) = σ ∧
    conditionalMutualInfo (gluedStateTypes (rightRecovery σ) ρ) = 0 ∧
    conditionalMutualInfo (groupLeft (gluedStateTypes (rightRecovery σ) ρ)) = 0 ∧
    (groupLeft (gluedStateTypes (rightRecovery σ) ρ)).val =
      tensorMapIdLM (leftRecovery ρ).toLinearMap σ.val := by
  have hρ' := (conditionalMutualInfo_eq_zero_iff ρ).mp hρ
  have hσ' := (conditionalMutualInfo_eq_zero_iff σ).mp hσ
  have hl : tensorMapIdLM (leftRecovery ρ).toLinearMap
      (marginalBC ρ).val = (groupLeft ρ).val := leftRecovery_recovers ρ hρ'
  have hr : idTensorMapLM (rightRecovery σ).toLinearMap
      (marginalAB σ).val = σ.val := rightRecovery_recovers σ hσ'
  have hm := gluedStateTypes_parents (leftRecovery ρ) (rightRecovery σ)
    ρ σ hoverlap hl hr
  have heq : (groupLeft (gluedStateTypes (rightRecovery σ) ρ)).val =
      tensorMapIdLM (leftRecovery ρ).toLinearMap σ.val := by
    rw [groupLeft_gluedStateTypes]
    exact gluedState_eq_leftRecovery (leftRecovery ρ) (rightRecovery σ)
      (groupLeft ρ) σ hl (by
        change idTensorMapLM _ (marginalBC ρ).val = _
        rw [hoverlap]
        exact hr)
  refine ⟨hm.1, hm.2, ?_, ?_, heq⟩
  · exact (conditionalMutualInfo_eq_zero_iff _).mpr
      (isMarkov_rightEndpointMap (rightRecovery σ).toLinearMap
        (rightRecovery σ).cptp ρ.val ⟨ρ.positive, ρ.trace_one⟩ hρ')
  · have hs := isMarkov_leftEndpointMap (leftRecovery ρ).toLinearMap
      (leftRecovery ρ).cptp σ.val ⟨σ.positive, σ.trace_one⟩ hσ'
    have heq' : (groupLeft (gluedStateTypes (rightRecovery σ) ρ)).val =
        leftEndpointMapTypes (leftRecovery ρ).toLinearMap σ.val := by
      rw [groupLeft_gluedStateTypes]
      exact gluedState_eq_leftRecovery (leftRecovery ρ) (rightRecovery σ)
        (groupLeft ρ) σ hl (by
          change idTensorMapLM _ (marginalBC ρ).val = _
          rw [hoverlap]
          exact hr)
    exact (conditionalMutualInfo_eq_zero_iff _).mpr
      ((isMarkov_congr heq' _ _).mpr hs)

/-- **Boundary gluing, quantum core.**  (1) For fixed `σ` on `BCD` there is one
channel `Φ : C → CD` such that, for every exterior type `A` and every compatible
Markov `ρ` on `ABC`, `τ = (id_{AB} ⊗ Φ)(ρ)` has the required marginals and both
enlarged CMIs vanish.  (2) For fixed `ρ` on `ABC` there is one channel `Φ' : B → AB`
such that for every exterior type `D` and compatible Markov `σ`, the glued state
satisfies `τ = (Φ' ⊗ id_{CD})(σ)` (in the `(AB)(CD)` grouping), has the required
marginals and both CMIs vanish.  (3) For each compatible pair both recovery
representations hold for one and the same `τ`. -/
theorem boundary_gluing_core :
    (∀ (σ : QState (B × C × D)), conditionalMutualInfo σ = 0 →
      ∃ Φ : QChannel C (C × D),
        ∀ (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × B × C)),
          (marginalBC ρ).val = (marginalAB σ).val →
          conditionalMutualInfo ρ = 0 →
          retainABCChannelTypes.mapState (gluedStateTypes Φ ρ) = ρ ∧
          discardLeftChannel.mapState (gluedStateTypes Φ ρ) = σ ∧
          conditionalMutualInfo (gluedStateTypes Φ ρ) = 0 ∧
          conditionalMutualInfo (groupLeft (gluedStateTypes Φ ρ)) = 0) ∧
    (∀ (ρ : QState (A × B × C)), conditionalMutualInfo ρ = 0 →
      ∃ Φ' : QChannel B (A × B),
        ∀ (D : Type*) [Fintype D] [DecidableEq D] (σ : QState (B × C × D)),
          (marginalBC ρ).val = (marginalAB σ).val →
          conditionalMutualInfo σ = 0 →
          ∃ τ : QState (A × B × C × D),
            retainABCChannelTypes.mapState τ = ρ ∧
            discardLeftChannel.mapState τ = σ ∧
            conditionalMutualInfo τ = 0 ∧
            conditionalMutualInfo (groupLeft τ) = 0 ∧
            (groupLeft τ).val = tensorMapIdLM Φ'.toLinearMap σ.val) ∧
    (∀ (ρ : QState (A × B × C)) (σ : QState (B × C × D)),
      (marginalBC ρ).val = (marginalAB σ).val →
      conditionalMutualInfo ρ = 0 → conditionalMutualInfo σ = 0 →
      ∃ τ : QState (A × B × C × D),
        retainABCChannelTypes.mapState τ = ρ ∧
        discardLeftChannel.mapState τ = σ ∧
        conditionalMutualInfo τ = 0 ∧
        conditionalMutualInfo (groupLeft τ) = 0 ∧
        τ = gluedStateTypes (rightRecovery σ) ρ ∧
        (groupLeft τ).val = tensorMapIdLM (leftRecovery ρ).toLinearMap σ.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    exact exists_uniform_markov_gluing_channel_cmi σ hσ
  · intro ρ hρ
    refine ⟨leftRecovery ρ, ?_⟩
    intro D _ _ σ hov hσ
    obtain ⟨h1, h2, h3, h4, h5⟩ := gluing_petz ρ σ hov hρ hσ
    exact ⟨_, h1, h2, h3, h4, h5⟩
  · intro ρ σ hov hρ hσ
    obtain ⟨h1, h2, h3, h4, h5⟩ := gluing_petz ρ σ hov hρ hσ
    exact ⟨_, h1, h2, h3, h4, rfl, h5⟩

/-- **Relative boundary gluing** (`cor:boundary_gluing_rel`): the abstract system
`P` is adjoined to `A`.  The channel `Φ : C → CD` is chosen from `σ` alone, before
`P`, `A` and the state on `PABC`; it acts trivially on `P`, `A`, `B`. -/
theorem boundary_gluing_core_rel
    (σ : QState (B × C × D)) (hσ : conditionalMutualInfo σ = 0) :
    ∃ Φ : QChannel C (C × D),
      ∀ (P : Type*) [Fintype P] [DecidableEq P]
        (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState ((P × A) × B × C)),
        (marginalBC ρ).val = (marginalAB σ).val →
        conditionalMutualInfo ρ = 0 →
        retainABCChannelTypes.mapState (gluedStateTypes Φ ρ) = ρ ∧
        discardLeftChannel.mapState (gluedStateTypes Φ ρ) = σ ∧
        conditionalMutualInfo (gluedStateTypes Φ ρ) = 0 ∧
        conditionalMutualInfo (groupLeft (gluedStateTypes Φ ρ)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_uniform_markov_gluing_channel_cmi σ hσ
  exact ⟨Φ, fun P _ _ A _ _ ρ => hΦ (P × A) ρ⟩

end ExtendibilityPaper.MarkovGluing

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.MarkovGluing.gluing_petz,
      ``ExtendibilityPaper.MarkovGluing.boundary_gluing_core,
      ``ExtendibilityPaper.MarkovGluing.boundary_gluing_core_rel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
