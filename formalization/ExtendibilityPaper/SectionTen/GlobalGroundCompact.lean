import ExtendibilityPaper.SectionTen.UnboundedComplementLTQO
import ExtendibilityPaper.SectionNine.BridgeCompactness
import Mathlib.Analysis.Convex.KreinMilman

/-! Finite-marginal coordinates for frustration-free ground states on an
arbitrary set of sites. Compatibility and the local ground equations cut
out a closed subset of the product of compact density-matrix spaces. -/
noncomputable section
open Set Matrix Filter Topology
namespace ExtendibilityPaper.SectionTen
open FiniteSystem
universe u
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι : Type*}

theorem isCompact_state_values (A : Type*) [Fintype A] [DecidableEq A] :
    IsCompact (range (QState.val (A:=A))) := by
  letI : TopologicalSpace.PseudoMetrizableSpace (Operator A) := by
    change TopologicalSpace.PseudoMetrizableSpace (A → A → ℂ)
    infer_instance
  apply isCompact_iff_isSeqCompact.mpr
  intro v hv
  choose states eq using hv
  obtain ⟨ρ,f,hf,lim⟩ := SectionNine.exists_state_subsequence states
  exact ⟨ρ.val,⟨ρ,rfl⟩,f,hf,by simpa only [eq, Function.comp_def] using lim⟩

/-- The coordinates consist of one physical density matrix for every finite
window. The equation for a term is tested on its own support. -/
def groundCoordinates (K : LocalHamiltonian H ι) :
    Set ((s : Finset Ω) → Operator (Basis H s)) :=
  (univ.pi fun s => range (QState.val (A:=Basis H s))) ∩
  {x | (∀ s t (h : t ⊆ s), (restriction (H:=H) h).toLinearMap (x s) = x t) ∧
    ∀ i, K.Q i * x (K.support i) = x (K.support i)}

theorem isCompact_groundCoordinates (K : LocalHamiltonian H ι) :
    IsCompact (groundCoordinates K) := by
  apply (isCompact_univ_pi fun s => isCompact_state_values (Basis H s)).inter_right
  apply IsClosed.inter
  · change IsClosed {x : (s : Finset Ω) → Operator (Basis H s) |
        ∀ s t (h : t ⊆ s), (restriction (H:=H) h).toLinearMap (x s) = x t}
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun h =>
      isClosed_eq ((restriction (H:=H) h).toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_apply s)) (continuous_apply t)
  · change IsClosed {x : (s : Finset Ω) → Operator (Basis H s) |
        ∀ i, K.Q i * x (K.support i) = x (K.support i)}
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_const.mul (continuous_apply (K.support i))) (continuous_apply (K.support i))

theorem mem_groundCoordinates_iff (K : LocalHamiltonian H ι)
    (x : (s : Finset Ω) → Operator (Basis H s)) :
    x ∈ groundCoordinates K ↔ ∃ ψ : GlobalState H,
      ψ.ZeroEnergy K ∧ ∀ s, (ψ.state s).val = x s := by
  constructor
  · rintro ⟨values,compat,ground⟩
    choose states hs using fun s => values s (mem_univ s)
    let ψ : GlobalState H := {
      state := states
      consistent := by
        intro s t h
        apply QState.ext
        change (restriction (H:=H) h).toLinearMap (states s).val = (states t).val
        simpa only [hs] using compat s t h }
    refine ⟨ψ,?_,hs⟩
    intro s i hi
    rw [ψ.consistent]
    change K.Q i * (states _).val = (states _).val
    rw [hs]
    exact ground i
  · rintro ⟨ψ,ground,coord⟩
    refine ⟨fun s _ => ⟨ψ.state s,coord s⟩,?_,?_⟩
    · intro s t h
      rw [←coord,←coord]
      exact congrArg QState.val (ψ.consistent h)
    · intro i
      rw [←coord]
      have hz := ground (K.support i) i (Finset.Subset.refl _)
      rwa [ψ.consistent] at hz

end ExtendibilityPaper.SectionTen
