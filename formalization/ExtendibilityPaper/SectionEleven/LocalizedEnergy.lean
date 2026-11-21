import ExtendibilityPaper.SectionEleven.LocalOperation
import ExtendibilityPaper.SectionTen.LocalHamiltonian

/-! Localized excitations for the projection Hamiltonians of Section 10. -/

noncomputable section
namespace ExtendibilityPaper.SectionEleven
open FiniteSystem SectionTen

variable {Ω ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)

/-- Every term disjoint from the excitation has zero expectation. -/
def ZeroOutside (X : Finset Ω) (ρ : GlobalState H) : Prop :=
  ∀ i, Disjoint (K.support i) X →
    K.Q i * (ρ.state (K.support i)).val = (ρ.state (K.support i)).val

theorem ZeroOutside.on_window {X W : Finset Ω} {ρ : GlobalState H}
    (hρ : ZeroOutside K X ρ) (hWX : Disjoint W X) : K.ZeroEnergy (ρ.state W) := by
  intro i hi
  rw [ρ.consistent]
  exact hρ i (hWX.mono_left hi)

/-- LTQO gives the reference density on each tested ball whose buffer avoids X. -/
theorem ltqo_marginal {X A W : Finset Ω} {σ ρ : GlobalState H}
    (hσ : ZeroOutside K ∅ σ) (hρ : ZeroOutside K X ρ)
    (hAW : A ⊆ W) (hltqo : K.LTQO hAW) (hWX : Disjoint W X) :
    ρ.state A = σ.state A := by
  have he := hltqo (ρ.state W) (σ.state W)
    (hρ.on_window K hWX) (hσ.on_window K (by simp))
  simpa only [ρ.consistent, σ.consistent] using he

/-- It suffices to check terms disjoint from Y that touch the operation's
support. Every other term keeps its initial marginal even on the infinite lattice. -/
theorem zeroOutside_applyLocal {X Y B : Finset Ω} {ρ : GlobalState H}
    (M : QChannel (Basis H B) (Basis H B))
    (hXB : X ⊆ B) (hρ : ZeroOutside K X ρ)
    (hnear : ∀ i, Disjoint (K.support i) Y → ¬ Disjoint (K.support i) B →
      K.Q i * ((applyLocal M ρ).state (K.support i)).val =
        ((applyLocal M ρ).state (K.support i)).val) :
    ZeroOutside K Y (applyLocal M ρ) := by
  intro i hi
  by_cases hfar : Disjoint (K.support i) B
  · rw [applyLocal_disjoint M ρ hfar]
    exact hρ i (hfar.mono_right hXB)
  · exact hnear i hi hfar

section PositiveTerms
open Matrix
open scoped ComplexOrder

variable (support : ι → Finset Ω) (h : (i : ι) → Operator (Basis H (support i)))
variable (hpos : ∀ i, (h i).PosSemidef)

/-- Arbitrary positive local terms determine the same zero-energy constraints
as the orthogonal projections onto their kernels. -/
def kernelHamiltonian : LocalHamiltonian H ι where
  support := support
  Q i := 1 - (hpos i).supportProj
  projection i := isStarProjection_iff'.mpr
    ⟨(hpos i).isHermitian.one_sub_supportProj_idem, (hpos i).isHermitian.one_sub_supportProj_isHermitian.eq⟩

theorem kernel_fixed_iff (i : ι) (ψ : QState (Basis H (support i))) :
    (1 - (hpos i).supportProj) * ψ.val = ψ.val ↔ energy (h i) ψ = 0 := by
  rw [sub_mul, one_mul, sub_eq_self, energy_zero_iff_mul_zero _ (hpos i)]
  constructor
  · intro hz
    calc
      h i * ψ.val = (h i * (hpos i).supportProj) * ψ.val := by rw [(hpos i).mul_supportProj_self]
      _ = 0 := by rw [Matrix.mul_assoc, hz, mul_zero]
  · intro hz
    have horth := (hpos i).supportProj_mul_supportProj_eq_zero_of_mul_eq_zero ψ.positive hz
    calc
      _ = (hpos i).supportProj * (ψ.positive.supportProj * ψ.val) := by rw [ψ.positive.supportProj_mul_self]
      _ = 0 := by rw [← Matrix.mul_assoc, horth, zero_mul]

/-- Localization for positive interactions has exactly its expectation-value
meaning term by term, including an infinite family of finite-support terms. -/
theorem zeroOutside_kernelHamiltonian_iff (X : Finset Ω) (ρ : GlobalState H) :
    ZeroOutside (kernelHamiltonian support h hpos) X ρ ↔
      ∀ i, Disjoint (support i) X → energy (h i) (ρ.state (support i)) = 0 :=
  ⟨fun hm i hd => (kernel_fixed_iff support h hpos i _).mp (hm i hd),
   fun hm i hd => (kernel_fixed_iff support h hpos i _).mpr (hm i hd)⟩

end PositiveTerms
end ExtendibilityPaper.SectionEleven
