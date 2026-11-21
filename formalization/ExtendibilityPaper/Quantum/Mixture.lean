import ExtendibilityPaper.Quantum.StateSet

/-! Actual convex combinations of density matrices and their channel images. -/
noncomputable section
open scoped ComplexOrder
namespace ExtendibilityPaper
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def QState.mix (ρ σ : QState A) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : QState A where
  val := a • ρ.val + b • σ.val
  positive := (ρ.positive.smul ha).add (σ.positive.smul hb)
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, σ.trace_one,
      ← add_smul, hab, one_smul]

theorem QChannel.mapState_mix (Φ : QChannel A B) (ρ σ : QState A)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Φ.mapState (ρ.mix σ a b ha hb hab) =
      (Φ.mapState ρ).mix (Φ.mapState σ) a b ha hb hab := by
  apply QState.ext
  change Φ.toLinearMap (a • ρ.val + b • σ.val) = _
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  rfl

theorem QState.mix_self (ρ : QState A) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ρ.mix ρ a b ha hb hab = ρ := by
  apply QState.ext
  change a • ρ.val + b • ρ.val = ρ.val
  rw [← add_smul, hab, one_smul]

theorem StateSet.isConvex_iff_mix (S : StateSet A) :
    S.IsConvex ↔ ∀ ρ ∈ S, ∀ σ ∈ S, ∀ a b : ℝ,
      ∀ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1), ρ.mix σ a b ha hb hab ∈ S := by
  constructor
  · intro h ρ hρ σ hσ a b ha hb hab
    obtain ⟨τ, hτ, he⟩ := h ⟨ρ, hρ, rfl⟩ ⟨σ, hσ, rfl⟩ ha hb hab
    have ht : τ = ρ.mix σ a b ha hb hab := QState.ext he
    rwa [← ht]
  · intro h
    change Convex ℝ (QState.val '' S)
    rintro X ⟨ρ, hρ, rfl⟩ Y ⟨σ, hσ, rfl⟩ a b ha hb hab
    exact ⟨ρ.mix σ a b ha hb hab, h ρ hρ σ hσ a b ha hb hab, rfl⟩

end ExtendibilityPaper
