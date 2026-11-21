import ExtendibilityPaper.Quantum.MarkovCore
import ExtendibilityPaper.Quantum.MarkovRecoveryTypes
import ExtendibilityPaper.Quantum.ConditionalInformation

/-!
# Uniform Markov gluing on arbitrary finite systems

Source: manuscript Lemma `lem:merging_lemma`.
One channel chosen from the right parent works for every left external system.
The equality on the overlap is the entire joint `BC` density matrix. The state
constructed here is positive and normalized by its CPTP construction, including
when either parent is singular.

`exists_uniform_markov_gluing_channel_cmi` states the result using numerical
conditional mutual information. The construction is algebraic; geometric
applications must establish both Markov hypotheses and the joint overlap.
-/

noncomputable section

namespace ExtendibilityPaper.MarkovGluing

open MarkovTensor Matrix
open scoped ComplexOrder

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Apply `β : C → CD` beside A and B to obtain a positive normalized ABCD state.
Preservation of the ABC parent requires the hypotheses proved below. -/
def gluedStateTypes (β : QChannel C (C × D)) (ρ : QState (A × B × C)) :
    QState (A × B × C × D) :=
  ((β.ancilla B).ancilla A).mapState ρ

/-- Trace out the final factor of the merged density matrix. -/
def retainABCChannelTypes : QChannel (A × B × C × D) (A × B × C) :=
  (discardRightChannel.ancilla B).ancilla A

theorem groupLeft_gluedStateTypes (β : QChannel C (C × D))
    (ρ : QState (A × B × C)) :
    groupLeft (gluedStateTypes β ρ) = gluedState β (groupLeft ρ) := by
  apply QState.ext
  rfl

/-- Actual restriction channels preserve both parents of the recovery square. -/
theorem gluedStateTypes_parents
    (α : QChannel B (A × B)) (β : QChannel C (C × D))
    (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (hoverlap : (marginalBC ρ).val = (marginalAB σ).val)
    (hαρ : tensorMapIdLM α.toLinearMap (marginalBC ρ).val = (groupLeft ρ).val)
    (hβσ : idTensorMapLM β.toLinearMap (marginalAB σ).val = σ.val) :
    retainABCChannelTypes.mapState (gluedStateTypes β ρ) = ρ ∧
      discardLeftChannel.mapState (gluedStateTypes β ρ) = σ := by
  have h := gluedState_marginals α β (groupLeft ρ) σ hoverlap hαρ hβσ
  constructor
  · apply QState.ext
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    exact congrArg (fun X => X ((a,b),c) ((a',b'),c')) h.1
  · apply QState.ext
    exact h.2

/-- A Markov right parent determines one gluing channel for every compatible
Markov left parent and every finite left exterior system.

The overlap hypothesis is equality of the entire BC density matrix. The
conclusions retain both parent states and give the enlarged Markov conditions
`I(A:CD | B) = 0` and `I(AB:D | C) = 0`. -/
theorem exists_uniform_markov_gluing_channel
    (σ : QState (B × C × D)) (hσ : IsMarkov σ.val σ.positive.isHermitian) :
    ∃ β : QChannel C (C × D),
      ∀ (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × B × C)),
        (marginalBC ρ).val = (marginalAB σ).val →
        IsMarkov ρ.val ρ.positive.isHermitian →
        retainABCChannelTypes.mapState (gluedStateTypes β ρ) = ρ ∧
        discardLeftChannel.mapState (gluedStateTypes β ρ) = σ ∧
        IsMarkov (gluedStateTypes β ρ).val (gluedStateTypes β ρ).positive.isHermitian ∧
        IsMarkov (groupLeft (gluedStateTypes β ρ)).val
          (groupLeft (gluedStateTypes β ρ)).positive.isHermitian := by
  refine ⟨rightRecovery σ, ?_⟩
  intro A _ _ ρ hoverlap hρ
  have hl : tensorMapIdLM (leftRecovery ρ).toLinearMap
      (marginalBC ρ).val = (groupLeft ρ).val := leftRecovery_recovers ρ hρ
  have hr : idTensorMapLM (rightRecovery σ).toLinearMap
      (marginalAB σ).val = σ.val := rightRecovery_recovers σ hσ
  have hm := gluedStateTypes_parents (leftRecovery ρ) (rightRecovery σ)
    ρ σ hoverlap hl hr
  refine ⟨hm.1, hm.2, ?_, ?_⟩
  · exact isMarkov_rightEndpointMap (rightRecovery σ).toLinearMap
      (rightRecovery σ).cptp ρ.val ⟨ρ.positive, ρ.trace_one⟩ hρ
  · have heq : (groupLeft (gluedStateTypes (rightRecovery σ) ρ)).val =
        leftEndpointMapTypes (leftRecovery ρ).toLinearMap σ.val :=
      gluedState_eq_leftRecovery (leftRecovery ρ) (rightRecovery σ)
        (groupLeft ρ) σ hl (by
          change idTensorMapLM _ (marginalBC ρ).val = _
          rw [hoverlap]
          exact hr)
    have hs := isMarkov_leftEndpointMap (leftRecovery ρ).toLinearMap
      (leftRecovery ρ).cptp σ.val ⟨σ.positive, σ.trace_one⟩ hσ
    exact (isMarkov_congr heq _ _).mpr hs

/-- Manuscript merging lemma with numerical CMI and a uniform channel.

The right parent `σ` determines `β` before the exterior `A` and left parent
`ρ` are chosen. The two final equalities are respectively `I(A:CD | B) = 0`
and `I(AB:D | C) = 0` for the same glued state. -/
theorem exists_uniform_markov_gluing_channel_cmi
    (σ : QState (B × C × D)) (hσ : conditionalMutualInfo σ = 0) :
    ∃ β : QChannel C (C × D),
      ∀ (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × B × C)),
        (marginalBC ρ).val = (marginalAB σ).val →
        conditionalMutualInfo ρ = 0 →
        retainABCChannelTypes.mapState (gluedStateTypes β ρ) = ρ ∧
        discardLeftChannel.mapState (gluedStateTypes β ρ) = σ ∧
        conditionalMutualInfo (gluedStateTypes β ρ) = 0 ∧
        conditionalMutualInfo (groupLeft (gluedStateTypes β ρ)) = 0 := by
  obtain ⟨β, hβ⟩ := exists_uniform_markov_gluing_channel σ
    ((conditionalMutualInfo_eq_zero_iff σ).mp hσ)
  refine ⟨β, ?_⟩
  intro A _ _ ρ hoverlap hρ
  obtain ⟨hleft, hright, hMleft, hMright⟩ := hβ A ρ hoverlap
    ((conditionalMutualInfo_eq_zero_iff ρ).mp hρ)
  exact ⟨hleft, hright, (conditionalMutualInfo_eq_zero_iff _).mpr hMleft,
    (conditionalMutualInfo_eq_zero_iff _).mpr hMright⟩

end ExtendibilityPaper.MarkovGluing
