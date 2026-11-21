import ExtendibilityPaper.SectionTen.AbstractCompletionSite
import ExtendibilityPaper.SectionTen.SphericalLTQO

/-! The Hamiltonian after adjoining one fresh site.

Every local term keeps its support among the original sites and no term
acts on the new site. Zero energy, LTQO, spherical LTQO and commutation on
windows of original sites hold for the lifted Hamiltonian exactly when they
hold for the original one. Only the direction from the original system to
the lifted one is needed for hypotheses. -/

noncomputable section
universe u
open Matrix

namespace ExtendibilityPaper.SectionTen
open FiniteSystem LocalPurifiabilityEntropy MarkovTensor

variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {ι : Type*} (K : LocalHamiltonian H ι)
variable (Aux : Type u) [Fintype Aux] [DecidableEq Aux]
variable {S T A W O M C X : Finset Ω} {S' T' A' W' O' M' C' X' : Finset (Option Ω)}

namespace LocalHamiltonian

/-- The same interaction terms on the system with one fresh site. -/
def adjoin : LocalHamiltonian (AdjoinFamily H Aux) ι where
  support i := liftSet (K.support i)
  Q i := liftObservable H Aux (isLift_liftSet (K.support i)) (K.Q i)
  projection i := (K.projection i).map _

variable {K Aux}

theorem adjoin_support_subset_iff (hS : IsLift S S') (i : ι) :
    (K.adjoin Aux).support i ⊆ S' ↔ K.support i ⊆ S :=
  hS.subset_iff (isLift_liftSet (K.support i))

/-- A lifted state has zero energy exactly when the original state does. -/
theorem zeroEnergy_lift_iff (hS : IsLift S S') (ρ : QState (Basis H S)) :
    (K.adjoin Aux).ZeroEnergy ((liftChannel H Aux hS).mapState ρ) ↔ K.ZeroEnergy ρ := by
  constructor
  · intro h i hi
    have hi' : liftSet (K.support i) ⊆ S' := (hS.subset_iff (isLift_liftSet _)).mpr hi
    have h' : liftObservable H Aux (isLift_liftSet (K.support i)) (K.Q i) *
        (restrictState hi' ((liftChannel H Aux hS).mapState ρ)).val =
        (restrictState hi' ((liftChannel H Aux hS).mapState ρ)).val := h i hi'
    rw [restrictState_lift hS (isLift_liftSet _) hi hi'] at h'
    change liftObservable H Aux _ (K.Q i) * liftObservable H Aux _ (restrictState hi ρ).val =
      liftObservable H Aux _ (restrictState hi ρ).val at h'
    rw [← map_mul] at h'
    exact liftObservable_injective _ h'
  · intro h i hi0
    have hi' : liftSet (K.support i) ⊆ S' := hi0
    have hi := (hS.subset_iff (isLift_liftSet _)).mp hi'
    change liftObservable H Aux (isLift_liftSet (K.support i)) (K.Q i) *
        (restrictState hi' ((liftChannel H Aux hS).mapState ρ)).val =
        (restrictState hi' ((liftChannel H Aux hS).mapState ρ)).val
    rw [restrictState_lift hS (isLift_liftSet _) hi hi']
    change liftObservable H Aux _ (K.Q i) * liftObservable H Aux _ (restrictState hi ρ).val =
      liftObservable H Aux _ (restrictState hi ρ).val
    rw [← map_mul, h i hi]

theorem zeroEnergy_lower_iff (hS : IsLift S S') (ρ : QState (Basis (AdjoinFamily H Aux) S')) :
    K.ZeroEnergy ((lowerChannel H Aux hS).mapState ρ) ↔ (K.adjoin Aux).ZeroEnergy ρ := by
  rw [← zeroEnergy_lift_iff (Aux := Aux) hS, lift_lower_state]

/-- Ordinary LTQO on windows of original sites passes to the lifted system. -/
theorem LTQO.adjoin (hA : IsLift A A') (hW : IsLift W W') {hAW : A ⊆ W} (hAW' : A' ⊆ W')
    (h : K.LTQO hAW) : (K.adjoin Aux).LTQO hAW' := by
  intro ρ τ hρ hτ
  have he := h _ _ ((zeroEnergy_lower_iff hW ρ).mpr hρ) ((zeroEnergy_lower_iff hW τ).mpr hτ)
  rw [restrictState_lower hW hA hAW hAW', restrictState_lower hW hA hAW hAW'] at he
  have hl := congrArg (liftChannel H Aux hA).mapState he
  rwa [lift_lower_state, lift_lower_state] at hl

/-- Commutation of the terms inside a window passes to the lifted system. -/
theorem CommutingOn.adjoin (hA : IsLift A A') (h : K.CommutingOn A) :
    (K.adjoin Aux).CommutingOn A' := by
  intro i hi0 j hj0
  have hi' : liftSet (K.support i) ⊆ A' := hi0
  have hj' : liftSet (K.support j) ⊆ A' := hj0
  have hi := (hA.subset_iff (isLift_liftSet _)).mp hi'
  have hj := (hA.subset_iff (isLift_liftSet _)).mp hj'
  change Commute
    (embedObservable hi' (liftObservable H Aux (isLift_liftSet (K.support i)) (K.Q i)))
    (embedObservable hj' (liftObservable H Aux (isLift_liftSet (K.support j)) (K.Q j)))
  rw [embedObservable_lift hA (isLift_liftSet _) hi hi',
    embedObservable_lift hA (isLift_liftSet _) hj hj']
  exact (h i hi j hj).map _

end LocalHamiltonian

section Ancilla
variable {K Aux}
variable {Y : Type u} [Fintype Y] [DecidableEq Y]

theorem ancilla_lift_lower_state (h : IsLift S S')
    (ρ : QState (Y × Basis (AdjoinFamily H Aux) S')) :
    ((liftChannel H Aux h).ancilla Y).mapState (((lowerChannel H Aux h).ancilla Y).mapState ρ) =
      ρ := by
  apply QState.ext
  rw [liftChannel, lowerChannel, BoundaryGluingCollar.reindex_ancilla_val, relabel_val,
    BoundaryGluingCollar.reindex_ancilla_val, relabel_val]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp

/-- Partial trace beside a spectator commutes with lowering. -/
theorem readWith_lower (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S) (hTS' : T' ⊆ S')
    (ρ : QState (Y × Basis (AdjoinFamily H Aux) S')) :
    readWith Y hTS (((lowerChannel H Aux hS).ancilla Y).mapState ρ) =
      ((lowerChannel H Aux hT).ancilla Y).mapState (readWith Y hTS' ρ) := by
  have hch : (restriction hTS).comp (lowerChannel H Aux hS) =
      (lowerChannel H Aux hT).comp (restriction hTS') := by
    apply qchannel_ext
    ext1 Z
    change (restriction hTS).toLinearMap ((lowerChannel H Aux hS).toLinearMap Z) =
      (lowerChannel H Aux hT).toLinearMap ((restriction hTS').toLinearMap Z)
    apply liftObservable_injective (Aux := Aux) hT
    rw [← restriction_liftObservable hS hT hTS hTS']
    have hround {U : Finset Ω} {U' : Finset (Option Ω)} (hU : IsLift U U')
        (V : Operator (Basis (AdjoinFamily H Aux) U')) :
        liftObservable H Aux hU ((lowerChannel H Aux hU).toLinearMap V) = V :=
      reindex_inverse_apply (liftBasis H Aux hU).symm V
    rw [hround, hround]
  have h := congrArg (fun Φ : QChannel (Basis (AdjoinFamily H Aux) S') (Basis H T) =>
    (Φ.ancilla Y).mapState ρ) hch
  simp only [QChannel.mapState_ancilla_comp] at h
  exact h

theorem traceLeft_lower (hS : IsLift S S') (ρ : QState (Y × Basis (AdjoinFamily H Aux) S')) :
    (QChannel.traceLeft Y (Basis H S)).mapState (((lowerChannel H Aux hS).ancilla Y).mapState ρ) =
      (lowerChannel H Aux hS).mapState ((QChannel.traceLeft Y _).mapState ρ) := by
  apply QState.ext
  change (QChannel.traceLeft Y (Basis H S)).toLinearMap
    (((lowerChannel H Aux hS).ancilla Y).toLinearMap ρ.val) =
    (lowerChannel H Aux hS).toLinearMap ((QChannel.traceLeft Y _).toLinearMap ρ.val)
  rw [QChannel.traceLeft_apply, QChannel.traceLeft_apply, ancilla_traceLeft]

theorem isPure_lower (hS : IsLift S S') {ρ : QState (Y × Basis (AdjoinFamily H Aux) S')}
    (hp : IsPure ρ) : IsPure (((lowerChannel H Aux hS).ancilla Y).mapState ρ) := by
  have he : ((lowerChannel H Aux hS).ancilla Y).mapState ρ =
      relabel (Equiv.prodCongr (Equiv.refl Y) (liftBasis H Aux hS)) ρ :=
    QState.ext (BoundaryGluingCollar.reindex_ancilla_val _ ρ)
  rw [he]
  exact hp.relabel _

end Ancilla

variable {K Aux}

/-- Spherical LTQO on windows of original sites passes to the lifted system. -/
theorem SphericalLTQO.adjoin (hO : IsLift O O') (hM : IsLift M M') (hC : IsLift C C')
    (hW : IsLift W W') (hX : IsLift X X') {hOM : O ⊆ M} {hMC : M ⊆ C} {hCW : C ⊆ W}
    {hWX : W ⊆ X} (hOM' : O' ⊆ M') (hMC' : M' ⊆ C') (hCW' : C' ⊆ W') (hWX' : W' ⊆ X')
    (h : SphericalLTQO K hOM hMC hCW hWX) :
    SphericalLTQO (K.adjoin Aux) hOM' hMC' hCW' hWX' := by
  intro ρ hρ Y _ _ ψ hp hm σ hσ he
  have hzρ := (LocalHamiltonian.zeroEnergy_lower_iff hX ρ).mpr hρ
  have hmψ : (QChannel.traceLeft Y (Basis H W)).mapState
      (((lowerChannel H Aux hW).ancilla Y).mapState ψ) =
      restrictState hWX ((lowerChannel H Aux hX).mapState ρ) := by
    rw [traceLeft_lower, hm, restrictState_lower hX hW hWX hWX']
  have hzσ : K.ZeroEnergy ((QChannel.traceLeft Y (Basis H C)).mapState
      (((lowerChannel H Aux hC).ancilla Y).mapState σ)) := by
    rw [traceLeft_lower]
    exact (LocalHamiltonian.zeroEnergy_lower_iff hC _).mpr hσ
  have heσ : readWith Y (hOM.trans hMC) (((lowerChannel H Aux hC).ancilla Y).mapState σ) =
      readWith Y ((hOM.trans hMC).trans hCW) (((lowerChannel H Aux hW).ancilla Y).mapState ψ) := by
    rw [readWith_lower hC hO (hOM.trans hMC) (hOM'.trans hMC'),
      readWith_lower hW hO ((hOM.trans hMC).trans hCW) ((hOM'.trans hMC').trans hCW'), he]
  have hres := h _ hzρ Y _ (isPure_lower hW hp) hmψ _ hzσ heσ
  rw [readWith_lower hC hM hMC hMC', readWith_lower hW hM (hMC.trans hCW) (hMC'.trans hCW')]
    at hres
  have hl := congrArg ((liftChannel H Aux hM).ancilla Y).mapState hres
  rwa [ancilla_lift_lower_state, ancilla_lift_lower_state] at hl

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.zeroEnergy_lift_iff,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.LTQO.adjoin,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.CommutingOn.adjoin,
      ``ExtendibilityPaper.SectionTen.SphericalLTQO.adjoin] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
