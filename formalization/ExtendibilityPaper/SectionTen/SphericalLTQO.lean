import ExtendibilityPaper.SectionTen.LocalHamiltonian
import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy

/-! The four nested sets below are the outer shell, the middle and outer
shells together, the entire collar, and the collar together with its core.
This represents each disjoint four-piece partition in Definition 10.2. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem LocalPurifiabilityEntropy

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)
variable {O M C W X : Finset Ω}

/-- Discard physical sites while retaining all correlations with the purifier. -/
abbrev readWith (Y : Type u) [Fintype Y] [DecidableEq Y] {V S : Finset Ω}
    (h : V ⊆ S) (ρ : QState (Y × Basis H S)) : QState (Y × Basis H V) :=
  ((restriction h).ancilla Y).mapState ρ

/-- The equality test in `eq:sltqo_equality` for a specified reference. -/
def SphericalAt {Y : Type u} [Fintype Y] [DecidableEq Y]
    (hOC : O ⊆ C) (hMC : M ⊆ C) (hCW : C ⊆ W)
    (ψ : QState (Y × Basis H W)) : Prop :=
  ∀ σ : QState (Y × Basis H C),
    K.ZeroEnergy ((QChannel.traceLeft Y (Basis H C)).mapState σ) →
    readWith Y hOC σ = readWith Y (hOC.trans hCW) ψ →
    readWith Y hMC σ = readWith Y (hMC.trans hCW) ψ

/-- Definition `definition:spherical_ltqo`, quantifying over every normalized
ground state on `X` and every actual finite purification of its marginal on
`W`. The paper's three shells are `C ∖ M`, `M ∖ O`, and `O`. -/
def SphericalLTQO (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X) : Prop :=
  ∀ ρ : QState (Basis H X), K.ZeroEnergy ρ →
    ∀ (Y : Type u) [Fintype Y] [DecidableEq Y] (ψ : QState (Y × Basis H W)),
      IsPure ψ →
      (QChannel.traceLeft Y (Basis H W)).mapState ψ = restrictState hWX ρ →
      SphericalAt K (hOM.trans hMC) hMC hCW ψ

theorem SphericalAt.mono {Y : Type u} [Fintype Y] [DecidableEq Y]
    {O' M' : Finset Ω} {hOC : O ⊆ C} {hMC : M ⊆ C} {hCW : C ⊆ W}
    {ψ : QState (Y × Basis H W)} (h : SphericalAt K hOC hMC hCW ψ)
    (hOO' : O ⊆ O') (hO'C : O' ⊆ C) (hM'M : M' ⊆ M) :
    SphericalAt K hO'C (hM'M.trans hMC) hCW ψ := by
  intro σ hσ he
  have hO := congrArg (readWith (H := H) Y hOO') he
  have hM := h σ hσ (by simpa only [readWith, restriction_comp_ancilla_state] using hO)
  simpa only [readWith, restriction_comp_ancilla_state] using
    congrArg (readWith (H := H) Y hM'M) hM

/-- Proposition `prop:mono_SLTQO`. Enlarging the first shell shrinks `M`,
while enlarging the third shell enlarges `O`. -/
theorem SphericalLTQO.mono {O' M' : Finset Ω} {hOM : O ⊆ M} {hMC : M ⊆ C}
    {hCW : C ⊆ W} {hWX : W ⊆ X} (h : SphericalLTQO K hOM hMC hCW hWX)
    (hOO' : O ⊆ O') (hO'M' : O' ⊆ M') (hM'M : M' ⊆ M) :
    SphericalLTQO K hO'M' (hM'M.trans hMC) hCW hWX := by
  intro ρ hρ Y _ _ ψ hp hm
  exact SphericalAt.mono K (h ρ hρ Y ψ hp hm) hOO'
    ((hO'M'.trans hM'M).trans hMC) hM'M

end ExtendibilityPaper.SectionTen
