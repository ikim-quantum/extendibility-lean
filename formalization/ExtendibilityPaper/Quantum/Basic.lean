import QICLean.Channel.LocalizedKrausCPTP

/-!
# Finite quantum states and channels

The manuscript's states are positive semidefinite complex matrices of trace one.
Channels carry QICLean's rectangular Kraus CPTP certificate, so their complete
positivity includes arbitrary finite spectators and dimension-changing maps.
-/

noncomputable section

open scoped ComplexOrder

namespace ExtendibilityPaper

abbrev Operator (A : Type*) := Matrix A A ℂ

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- A density matrix, including singular states. -/
structure QState (A : Type*) [Fintype A] [DecidableEq A] where
  val : Operator A
  positive : val.PosSemidef
  trace_one : val.trace = 1

@[ext]
theorem QState.ext {ρ σ : QState A} (h : ρ.val = σ.val) : ρ = σ := by
  cases ρ
  cases σ
  simp_all

/-- A completely positive trace-preserving map between matrix algebras. -/
structure QChannel (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  toLinearMap : Operator A →ₗ[ℂ] Operator B
  cptp : IsKrausCPTP toLinearMap

namespace QChannel

def mapState (Φ : QChannel A B) (ρ : QState A) : QState B where
  val := Φ.toLinearMap ρ.val
  positive := Φ.cptp.map_posSemidef ρ.positive
  trace_one := (Φ.cptp.trace_map ρ.val).trans ρ.trace_one

def id : QChannel A A where
  toLinearMap := LinearMap.id
  cptp := isKrausCPTP_id

def comp (Ψ : QChannel B C) (Φ : QChannel A B) : QChannel A C where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  cptp := isKrausCPTP_comp Φ.cptp Ψ.cptp

def ancilla (D : Type*) [Fintype D] [DecidableEq D]
    (Φ : QChannel A B) : QChannel (D × A) (D × B) where
  toLinearMap := Matrix.idTensorMapLM Φ.toLinearMap
  cptp := Matrix.idTensorMapLM_isKrausCPTP Φ.cptp

@[simp]
theorem mapState_id (ρ : QState A) : (id : QChannel A A).mapState ρ = ρ := by
  ext
  rfl

@[simp]
theorem mapState_comp (Ψ : QChannel B C) (Φ : QChannel A B) (ρ : QState A) :
    (Ψ.comp Φ).mapState ρ = Ψ.mapState (Φ.mapState ρ) := by
  ext
  rfl

end QChannel

end ExtendibilityPaper
