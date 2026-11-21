import ExtendibilityPaper.SectionTen.SphericalLTQO
import ExtendibilityPaper.SectionTen.SiteObservables

/-! Restrict an arbitrary interaction family to the terms of a single
physical patch before constructing its finite-dimensional completion. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen.LocalHamiltonian
open FiniteSystem
variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι) {A O M C W V : Finset Ω}

def onWindow (A : Finset Ω) : LocalHamiltonian H {i // K.support i ⊆ A} where
  support i := K.support i.val
  Q i := K.Q i.val
  projection i := K.projection i.val

theorem zeroEnergy_onWindow (h : V ⊆ A) (ρ : QState (Basis H V)) :
    (K.onWindow A).ZeroEnergy ρ ↔ K.ZeroEnergy ρ :=
  ⟨fun hρ i hi => hρ ⟨i, hi.trans h⟩ hi, fun hρ i hi => hρ i.val hi⟩

theorem ltqo_onWindow (hVA : V ⊆ A) {hWV : W ⊆ V} (h : K.LTQO hWV) :
    (K.onWindow A).LTQO hWV := fun ρ τ hρ hτ =>
  h ρ τ ((K.zeroEnergy_onWindow hVA ρ).mp hρ) ((K.zeroEnergy_onWindow hVA τ).mp hτ)

theorem spherical_onWindow {hOM : O ⊆ M} {hMC : M ⊆ C} {hCW : C ⊆ W} {hWA : W ⊆ A}
    (h : SphericalLTQO K hOM hMC hCW hWA) :
    SphericalLTQO (K.onWindow A) hOM hMC hCW hWA := by
  intro ρ hρ Y _ _ ψ hp hm σ hσ he
  exact h ρ ((K.zeroEnergy_onWindow (Finset.Subset.refl _) ρ).mp hρ) Y ψ hp hm σ
    ((K.zeroEnergy_onWindow (hCW.trans hWA) _).mp hσ) he

theorem commuting_onWindow (hc : K.CommutingOn A) : (K.onWindow A).CommutingOn A :=
  fun i hi j hj => hc i.val hi j.val hj

end ExtendibilityPaper.SectionTen.LocalHamiltonian
