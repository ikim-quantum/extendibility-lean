import ExtendibilityPaper.Quantum.LocalPurifiability

/-!
# Local purifiability under local isometries

Separate isometric inclusions of the boundary and interior preserve the actual
three entropies in axiom A0. The construction includes dimension changes and
singular states, and derives the two transformed marginals by partial trace.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder Kronecker

namespace ExtendibilityPaper

variable {A A' B B' C C' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- A rectangular isometry defines a genuine quantum channel. -/
def QChannel.ofIsometry (V : Matrix A' A ℂ) (hV : Vᴴ * V = 1) : QChannel A A' where
  toLinearMap := singleKrausMap V
  cptp := singleKrausMap_isKrausCPTP V hV

/-- Include a state isometrically into a possibly larger Hilbert space. -/
def QState.isometricImage (ρ : QState A) (V : Matrix A' A ℂ) (hV : Vᴴ * V = 1) :
    QState A' :=
  (QChannel.ofIsometry V hV).mapState ρ

@[simp] theorem QState.isometricImage_val (ρ : QState A)
    (V : Matrix A' A ℂ) (hV : Vᴴ * V = 1) :
    (ρ.isometricImage V hV).val = V * ρ.val * Vᴴ := rfl

/-- Added zero eigenvalues make no contribution to von Neumann entropy. -/
theorem entropy_isometricImage (ρ : QState A) (V : Matrix A' A ℂ)
    (hV : Vᴴ * V = 1) : entropy (ρ.isometricImage V hV) = entropy ρ := by
  have hABeq : V * ρ.val * Vᴴ = V * (ρ.val * Vᴴ) := Matrix.mul_assoc _ _ _
  have hAB : (V * (ρ.val * Vᴴ)).IsHermitian :=
    hABeq ▸ (ρ.positive.mul_mul_conjTranspose_same V).isHermitian
  have hBAeq : (ρ.val * Vᴴ) * V = ρ.val := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBA : ((ρ.val * Vᴴ) * V).IsHermitian := hBAeq.symm ▸ ρ.positive.isHermitian
  calc
    entropy (ρ.isometricImage V hV) = vonNeumannEntropy (V * (ρ.val * Vᴴ)) hAB :=
      vonNeumannEntropy_congr hABeq _ _
    _ = vonNeumannEntropy ((ρ.val * Vᴴ) * V) hBA :=
      vonNeumannEntropy_mul_comm V (ρ.val * Vᴴ) hAB hBA
    _ = entropy ρ := vonNeumannEntropy_congr hBAeq _ _

omit [Fintype B] [DecidableEq B'] [Fintype C] [DecidableEq C'] in
theorem kronecker_isometry (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

/-- Apply independent isometric inclusions to the two physical subsystems. -/
def QState.localIsometricImage (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) : QState (B' × C') :=
  σ.isometricImage (U ⊗ₖ V) (kronecker_isometry U hU V hV)

@[simp] theorem QState.localIsometricImage_val (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    (σ.localIsometricImage U hU V hV).val = (U ⊗ₖ V) * σ.val * (U ⊗ₖ V)ᴴ := rfl

/-- The interior marginal transforms by its own isometry. -/
theorem purifiabilityMarginal_localIsometricImage (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    purifiabilityMarginal (σ.localIsometricImage U hU V hV) =
      (purifiabilityMarginal σ).isometricImage V hV := by
  apply QState.ext
  simp only [purifiabilityMarginal, QChannel.mapState, QChannel.traceLeft_apply,
    QState.localIsometricImage_val, QState.isometricImage_val]
  exact partialTraceLeft_kronecker_conj_of_left_isometry U V hU σ.val

/-- The boundary marginal transforms by its own isometry. -/
theorem traceRight_localIsometricImage (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    (QChannel.traceRight B' C').mapState (σ.localIsometricImage U hU V hV) =
      ((QChannel.traceRight B C).mapState σ).isometricImage U hU := by
  apply QState.ext
  exact partialTraceRight_kronecker_conj_of_right_isometry U V hV σ.val

/-- Independent local isometries preserve the numerical A0 defect exactly. -/
theorem a0Defect_localIsometricImage (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    a0Defect (σ.localIsometricImage U hU V hV) = a0Defect σ := by
  unfold a0Defect
  rw [purifiabilityMarginal_localIsometricImage, traceRight_localIsometricImage,
    entropy_isometricImage, entropy_isometricImage]
  rw [QState.localIsometricImage, entropy_isometricImage]

/-- Local purifiability is invariant under separate local isometries. -/
theorem locallyPurifiable_localIsometricImage_iff (σ : QState (B × C))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1) :
    LocallyPurifiable (σ.localIsometricImage U hU V hV) ↔ LocallyPurifiable σ := by
  rw [locallyPurifiable_iff_a0, locallyPurifiable_iff_a0, a0Defect_localIsometricImage]

/-- An equivalent formulation for a supplied transformed density matrix. -/
theorem locallyPurifiable_iff_of_local_isometries
    (σ : QState (B × C)) (τ : QState (B' × C'))
    (U : Matrix B' B ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix C' C ℂ) (hV : Vᴴ * V = 1)
    (hτ : τ.val = (U ⊗ₖ V) * σ.val * (U ⊗ₖ V)ᴴ) :
    LocallyPurifiable τ ↔ LocallyPurifiable σ := by
  have heq : τ = σ.localIsometricImage U hU V hV := QState.ext hτ
  rw [heq]
  exact locallyPurifiable_localIsometricImage_iff σ U hU V hV

end ExtendibilityPaper
