import ExtendibilityPaper.SectionTen.LocalHamiltonian
import ExtendibilityPaper.Quantum.FiniteSystemGates

/-! Regional Hamiltonian and the actual one-term spherical completion from
Definition `def:spherical_completion`. The added projection is an operator
on the collar together with the new sites. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem
open scoped ComplexOrder

variable {Ω ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)

namespace LocalHamiltonian

/-- The physical observable `H_W`, obtained by extending each local term by
identity on the discarded sites (the trace adjoint of restriction). -/
def operatorOn [Fintype ι] (W : Finset Ω) : Operator (Basis H W) :=
  ∑ i : {j // K.support j ⊆ W},
    traceAdjointMap (restriction (H := H) i.property).toLinearMap (1 - K.Q i.val)

theorem operatorOn_positive [Fintype ι] (W : Finset Ω) : (K.operatorOn W).PosSemidef :=
  posSemidef_sum Finset.univ fun i _ =>
    (restriction (H := H) i.property).cptp.isKrausCP.traceAdjointMap.map_posSemidef
      (K.term_positive i.val)

theorem energy_operatorOn [Fintype ι] {W : Finset Ω} (ρ : QState (Basis H W)) :
    energy (K.operatorOn W) ρ = K.regionEnergy ρ := by
  simp only [operatorOn, energy, regionEnergy, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum, trace_traceAdjointMap_mul]
  rfl

theorem zeroEnergy_iff_operator_fixes [Fintype ι] {W : Finset Ω} (ρ : QState (Basis H W)) :
    K.ZeroEnergy ρ ↔ (K.operatorOn W) * ρ.val = 0 := by
  rw [K.zeroEnergy_iff_energy_eq_zero, ← K.energy_operatorOn,
    energy_zero_iff_mul_zero _ (K.operatorOn_positive W)]

/-- The ground-state face is closed under taking supported density matrices. -/
theorem ZeroEnergy.of_supported [Fintype ι] {W : Finset Ω} {ρ τ : QState (Basis H W)}
    (hz : K.ZeroEnergy ρ) (hs : τ.SupportedBy ρ) : K.ZeroEnergy τ := by
  rw [K.zeroEnergy_iff_energy_eq_zero, ← K.energy_operatorOn] at hz ⊢
  exact energy_zero_of_supported _ (K.operatorOn_positive W) ρ τ hz hs

/-- Any physical channel preserves support containment. Pulling back the
output support penalty gives a positive observable on the input. -/
theorem supported_map {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (F : QChannel S T) {ρ τ : QState S} (hs : τ.SupportedBy ρ) :
    (F.mapState τ).SupportedBy (F.mapState ρ) := by
  let D := supportHamiltonian (F.mapState ρ)
  let E := traceAdjointMap F.toLinearMap D
  have hpos : E.PosSemidef := F.cptp.isKrausCP.traceAdjointMap.map_posSemidef
    (supportHamiltonian_positive _)
  have he (s : QState S) : energy E s = energy D (F.mapState s) :=
    congrArg Complex.re (trace_traceAdjointMap_mul _ _ _)
  apply (supportHamiltonian_energy_zero_iff _ _).mp
  change energy D (F.mapState τ) = 0
  rw [← he]
  apply energy_zero_of_supported _ hpos ρ τ _ hs
  rw [he]
  exact supportHamiltonian_reference_energy _

/-- Theorem `thm:LTQO_purifiability` for the finite-site local Hamiltonian
above, with the collar and core separated by the physical basis equivalence. -/
theorem LTQO.locallyPurifiable [Fintype ι] {V A : Finset Ω} (hd : Disjoint V A)
    (h : K.LTQO (Finset.subset_union_right : A ⊆ V ∪ A))
    (ρ : QState (Basis H (V ∪ A))) (hz : K.ZeroEnergy ρ) :
    LocallyPurifiable ((QChannel.reindex (unionSplit hd)).mapState ρ) := by
  apply (locallyPurifiable_iff_fixedSupportedMarginal _).mpr
  intro τ hs
  let e := unionSplit (H := H) hd
  let s := (QChannel.reindex e.symm).mapState τ
  have hinv : (QChannel.reindex e.symm).mapState ((QChannel.reindex e).mapState ρ) = ρ :=
    QState.ext (reindex_inverse_apply e.symm ρ.val)
  have hs' : s.SupportedBy ρ := hinv ▸ supported_map (QChannel.reindex e.symm) hs
  have ht : (QChannel.reindex e).mapState s = τ := QState.ext (reindex_inverse_apply e τ.val)
  have eqn := h s ρ (ZeroEnergy.of_supported K hz hs') hz
  rw [restrictState_union_right hd s, restrictState_union_right hd ρ] at eqn
  change (QChannel.traceLeft _ _).mapState ((QChannel.reindex e).mapState s) = _ at eqn
  rwa [ht] at eqn

/-- Hamiltonian `H_A + (1-Q)`: only original terms lying inside `A`
are retained and the new term has the specified support `V`. -/
def addCap (A V : Finset Ω) (P : Operator (Basis H V)) (hp : IsStarProjection P) :
    LocalHamiltonian H (Option {i // K.support i ⊆ A}) where
  support
    | none => V
    | some i => K.support i.val
  Q
    | none => P
    | some i => K.Q i.val
  projection
    | none => hp
    | some i => K.projection i.val

theorem addCap_zeroEnergy_iff {A V W : Finset Ω} (hAW : A ⊆ W) (hVW : V ⊆ W)
    (P : Operator (Basis H V)) (hp : IsStarProjection P) (ρ : QState (Basis H W)) :
    (K.addCap A V P hp).ZeroEnergy ρ ↔
      K.ZeroEnergy (restrictState hAW ρ) ∧ P * (restrictState hVW ρ).val = (restrictState hVW ρ).val := by
  constructor
  · intro h
    refine ⟨?_, h none hVW⟩
    intro i hi
    rw [restrictState_trans]
    exact h (some ⟨i, hi⟩) (hi.trans hAW)
  · rintro ⟨h, hP⟩ ( _ | i ) _
    · exact hP
    · have hh := h i.val i.property
      rw [restrictState_trans] at hh
      exact hh

/-- On an original window that misses a cap site, adding the cap preserves
exactly the original ground-state constraints. -/
theorem addCap_inside_iff {A V S : Finset Ω} (hSA : S ⊆ A) (hV : ¬ V ⊆ S)
    (P : Operator (Basis H V)) (hp : IsStarProjection P) (ρ : QState (Basis H S)) :
    (K.addCap A V P hp).ZeroEnergy ρ ↔ K.ZeroEnergy ρ := by
  constructor
  · intro h i hi
    exact h (some ⟨i, hi.trans hSA⟩) hi
  · intro h j hj
    cases j with
    | none => exact (hV hj).elim
    | some i => exact h i.val hj

/-- Definition `def:spherical_completion`. The positive energy is the sum of
the original local penalties and a single projection penalty. Existence of
the unique simultaneous zero-energy state also gives frustration freeness. -/
structure SphericalCompletion (A B V : Finset Ω) where
  disjoint : Disjoint B A
  collar_subset : V ⊆ A
  cap : Operator (Basis H (B ∪ V))
  cap_projection : IsStarProjection cap
  unique_ground : ∃! ρ : QState (Basis H (B ∪ A)),
    (K.addCap A (B ∪ V) cap cap_projection).ZeroEnergy ρ

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
