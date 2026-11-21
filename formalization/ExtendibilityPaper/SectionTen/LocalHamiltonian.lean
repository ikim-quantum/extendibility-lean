import ExtendibilityPaper.Quantum.FiniteSystem
import ExtendibilityPaper.Quantum.LocalPurifiabilityLTQO

/-! Local projection terms, their zero-energy states, and finite-region LTQO
from Section 10. Expectation values use the actual partial trace to each
term's support. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper.SectionTen
open FiniteSystem

variable {Ω ι : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The local constraints of a Hamiltonian with terms `1 - Q i`. -/
structure LocalHamiltonian (ι : Type*) where
  support : ι → Finset Ω
  Q : (i : ι) → Operator (Basis H (support i))
  projection : ∀ i, IsStarProjection (Q i)

namespace LocalHamiltonian

variable {H} (K : LocalHamiltonian H ι) {U V W : Finset Ω}

/-- Each local term contained in the window fixes its own reduced state. -/
def ZeroEnergy (ρ : QState (Basis H W)) : Prop :=
  ∀ i (hi : K.support i ⊆ W),
    K.Q i * (restrictState hi ρ).val = (restrictState hi ρ).val

theorem penalty_positive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Operator S} (hP : IsStarProjection P) : (1 - P).PosSemidef := by
  have hp := isStarProjection_iff'.mp hP
  have hHerm : P.conjTranspose = P := hp.2
  have h := posSemidef_conjTranspose_mul_self (1 - P)
  simpa only [conjTranspose_sub, conjTranspose_one, hHerm, sub_mul, one_mul,
    mul_sub, mul_one, hp.1, sub_self, sub_zero] using h

theorem term_positive (i : ι) : (1 - K.Q i).PosSemidef :=
  penalty_positive (K.projection i)

/-- The expectation of the sum of all the local penalties contained in `W`. -/
def regionEnergy [Fintype ι] (ρ : QState (Basis H W)) : ℝ :=
  ∑ i : {j // K.support j ⊆ W},
    energy (1 - K.Q i.val) (restrictState i.property ρ)

/-- For finite term families the local projector test is exactly zero total energy. -/
theorem zeroEnergy_iff_energy_eq_zero [Fintype ι] (ρ : QState (Basis H W)) :
    K.ZeroEnergy ρ ↔ K.regionEnergy ρ = 0 := by
  classical
  have hterm (i : ι) (hi : K.support i ⊆ W) :
      energy (1 - K.Q i) (restrictState hi ρ) = 0 ↔
        K.Q i * (restrictState hi ρ).val = (restrictState hi ρ).val := by
    rw [energy_zero_iff_mul_zero _ (K.term_positive i), sub_mul, one_mul, sub_eq_zero, eq_comm]
  constructor
  · intro h
    exact Finset.sum_eq_zero fun i _ => (hterm i.val i.property).mpr (h i.val i.property)
  · intro h i hi
    apply (hterm i hi).mp
    apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j : {j // K.support j ⊆ W} =>
        energy (1 - K.Q j.val) (restrictState j.property ρ)) ?_).mp h ⟨i, hi⟩ (Finset.mem_univ _)
    intro j _
    exact (Complex.nonneg_iff.mp ((K.term_positive j.val).trace_mul_nonneg
      (restrictState j.property ρ).positive)).1

theorem ZeroEnergy.restrict {ρ : QState (Basis H W)} (h : K.ZeroEnergy ρ)
    (hVW : V ⊆ W) : K.ZeroEnergy (restrictState hVW ρ) := by
  intro i hi
  simpa only [restrictState_trans] using h i (hi.trans hVW)

/-- A cover suffices whenever each local term in the window lies inside one
of its two members. The members themselves may overlap. -/
theorem zeroEnergy_of_cover (hUW : U ⊆ W) (hVW : V ⊆ W)
    (cover : ∀ i, K.support i ⊆ W → K.support i ⊆ U ∨ K.support i ⊆ V)
    {ρ : QState (Basis H W)} (hU : K.ZeroEnergy (restrictState hUW ρ))
    (hV : K.ZeroEnergy (restrictState hVW ρ)) : K.ZeroEnergy ρ := by
  intro i hi
  rcases cover i hi with hu | hv
  · simpa only [restrictState_trans] using hU i hu
  · simpa only [restrictState_trans] using hV i hv

/-- Identity terms may be omitted from the cover since they fix every marginal. -/
theorem zeroEnergy_of_cover_nontrivial (hUW : U ⊆ W) (hVW : V ⊆ W)
    (cover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ W → K.support i ⊆ U ∨ K.support i ⊆ V)
    {ρ : QState (Basis H W)} (hU : K.ZeroEnergy (restrictState hUW ρ))
    (hV : K.ZeroEnergy (restrictState hVW ρ)) : K.ZeroEnergy ρ := by
  intro i hi
  by_cases hid : K.Q i = 1
  · rw [hid, one_mul]
  rcases cover i hid hi with hu | hv
  · simpa only [restrictState_trans] using hU i hu
  · simpa only [restrictState_trans] using hV i hv

/-- Definition `definition:ltqo`. Here `W = A ∪ A'` and `A ⊆ W`. -/
def LTQO {A W : Finset Ω} (hAW : A ⊆ W) : Prop :=
  ∀ ρ τ : QState (Basis H W), K.ZeroEnergy ρ → K.ZeroEnergy τ →
    restrictState hAW ρ = restrictState hAW τ

/-- Proposition `prop:mono_LTQO`: shrink the observed region and enlarge the window. -/
theorem LTQO.mono {A W A' W' : Finset Ω} {hAW : A ⊆ W}
    (h : K.LTQO hAW) (hA : A' ⊆ A) (hW : W ⊆ W') :
    K.LTQO ((hA.trans hAW).trans hW) := by
  intro ρ τ hρ hτ
  have he := h (restrictState hW ρ) (restrictState hW τ)
    (ZeroEnergy.restrict K hρ hW) (ZeroEnergy.restrict K hτ hW)
  simpa only [restrictState_trans] using congrArg (restrictState (H := H) hA) he

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
