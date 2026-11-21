import ExtendibilityPaper.SectionTen.SiteObservables
import ExtendibilityPaper.Quantum.BoundaryGluingCollar

/-! One fresh site adjoined to a spin system.

The purifier of a spherical completion is an abstract finite system. It is
realized here as a single new site `none` in `Option Ω` with an arbitrary
finite basis. A finite window of the original system and its image among the
sites `some j` have the same tensor basis, and partial traces and identity
extensions of observables commute with this identification. No site of the
original system is used for the purifier. -/

noncomputable section
universe u
open Matrix

namespace ExtendibilityPaper.SectionTen
open FiniteSystem

variable {Ω : Type u} [DecidableEq Ω]

/-- The site bases after adjoining one site `none` with basis `Aux`. -/
abbrev AdjoinFamily (H : Ω → Type u) (Aux : Type u) : Option Ω → Type u :=
  fun o => o.elim Aux H

instance adjoinFintype (H : Ω → Type u) [∀ i, Fintype (H i)] (Aux : Type u) [Fintype Aux] :
    ∀ o, Fintype (AdjoinFamily H Aux o)
  | none => inferInstanceAs (Fintype Aux)
  | some i => inferInstanceAs (Fintype (H i))

instance adjoinDecidableEq (H : Ω → Type u) [∀ i, DecidableEq (H i)] (Aux : Type u)
    [DecidableEq Aux] : ∀ o, DecidableEq (AdjoinFamily H Aux o)
  | none => inferInstanceAs (DecidableEq Aux)
  | some i => inferInstanceAs (DecidableEq (H i))

/-- `T` consists exactly of the original sites of `S`, none of them new. -/
def IsLift (S : Finset Ω) (T : Finset (Option Ω)) : Prop :=
  ∀ o, o ∈ T ↔ ∃ j ∈ S, some j = o

/-- The image of a window among the original sites. -/
abbrev liftSet (S : Finset Ω) : Finset (Option Ω) := S.map Function.Embedding.some

omit [DecidableEq Ω] in
theorem isLift_liftSet (S : Finset Ω) : IsLift S (liftSet S) := fun o => by
  simp [liftSet, Finset.mem_map]

namespace IsLift
variable {S T : Finset Ω} {S' T' : Finset (Option Ω)}

omit [DecidableEq Ω] in
theorem some_mem (h : IsLift S S') {j : Ω} : some j ∈ S' ↔ j ∈ S := by
  rw [h]
  constructor
  · rintro ⟨k, hk, hkj⟩
    exact Option.some.inj hkj ▸ hk
  · exact fun hj => ⟨j, hj, rfl⟩

omit [DecidableEq Ω] in
theorem none_not_mem (h : IsLift S S') : none ∉ S' := by
  intro hn
  obtain ⟨k, _, hk⟩ := (h _).mp hn
  cases hk

omit [DecidableEq Ω] in
theorem subset_iff (hS : IsLift S S') (hT : IsLift T T') : T' ⊆ S' ↔ T ⊆ S := by
  constructor
  · intro h j hj
    exact hS.some_mem.mp (h (hT.some_mem.mpr hj))
  · intro h o ho
    obtain ⟨j, hj, rfl⟩ := (hT _).mp ho
    exact hS.some_mem.mpr (h hj)

theorem sdiff (hS : IsLift S S') (hT : IsLift T T') : IsLift (S \ T) (S' \ T') := by
  intro o
  constructor
  · intro ho
    obtain ⟨hoS, hoT⟩ := Finset.mem_sdiff.mp ho
    obtain ⟨j, hj, rfl⟩ := (hS _).mp hoS
    exact ⟨j, Finset.mem_sdiff.mpr ⟨hj, fun hjT => hoT (hT.some_mem.mpr hjT)⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hjS, hjT⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hS.some_mem.mpr hjS, fun h => hjT (hT.some_mem.mp h)⟩

theorem union (hS : IsLift S S') (hT : IsLift T T') : IsLift (S ∪ T) (S' ∪ T') := by
  intro o
  constructor
  · intro ho
    rcases Finset.mem_union.mp ho with h | h
    · obtain ⟨j, hj, rfl⟩ := (hS _).mp h
      exact ⟨j, Finset.mem_union_left _ hj, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := (hT _).mp h
      exact ⟨j, Finset.mem_union_right _ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ (hS.some_mem.mpr h)
    · exact Finset.mem_union_right _ (hT.some_mem.mpr h)

omit [DecidableEq Ω] in
theorem eq_liftSet (h : IsLift S S') : S' = liftSet S := by
  ext o
  rw [h, isLift_liftSet S]

omit [DecidableEq Ω] in
theorem disjoint (hS : IsLift S S') (hT : IsLift T T') (h : Disjoint S T) : Disjoint S' T' := by
  refine Finset.disjoint_left.mpr fun o hoS hoT => ?_
  obtain ⟨j, hj, rfl⟩ := (hS _).mp hoS
  exact Finset.disjoint_left.mp h hj (hT.some_mem.mp hoT)

end IsLift

variable (H : Ω → Type u) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (Aux : Type u) [Fintype Aux] [DecidableEq Aux]
variable {S T : Finset Ω} {S' T' : Finset (Option Ω)}

/-- The tensor basis of a lifted window is that of the original window. -/
def liftBasis (h : IsLift S S') : Basis (AdjoinFamily H Aux) S' ≃ Basis H S where
  toFun x := fun j => x ⟨some j.val, h.some_mem.mpr j.property⟩
  invFun y := fun i =>
    match i with
    | ⟨some j, hj⟩ => y ⟨j, h.some_mem.mp hj⟩
    | ⟨none, hn⟩ => (h.none_not_mem hn).elim
  left_inv x := by
    funext i
    match i with
    | ⟨some j, hj⟩ => rfl
    | ⟨none, hn⟩ => exact (h.none_not_mem hn).elim
  right_inv y := rfl

/-- Lift of a physical channel input to the system with the fresh site. -/
def liftChannel (h : IsLift S S') : QChannel (Basis H S) (Basis (AdjoinFamily H Aux) S') :=
  QChannel.reindex (liftBasis H Aux h).symm

/-- Return from a lifted window to the original window. -/
def lowerChannel (h : IsLift S S') : QChannel (Basis (AdjoinFamily H Aux) S') (Basis H S) :=
  QChannel.reindex (liftBasis H Aux h)

/-- Lift of observables, as a star-algebra homomorphism. -/
def liftObservable (h : IsLift S S') :
    Operator (Basis H S) →⋆ₐ[ℂ] Operator (Basis (AdjoinFamily H Aux) S') :=
  reindexStarAlgHom (liftBasis H Aux h).symm

variable {H Aux}

theorem liftObservable_apply (h : IsLift S S') (X : Operator (Basis H S))
    (a b : Basis (AdjoinFamily H Aux) S') :
    liftObservable H Aux h X a b = X (liftBasis H Aux h a) (liftBasis H Aux h b) := rfl

theorem liftChannel_apply (h : IsLift S S') (X : Operator (Basis H S)) :
    (liftChannel H Aux h).toLinearMap X = liftObservable H Aux h X := rfl

theorem liftObservable_injective (h : IsLift S S') :
    Function.Injective (liftObservable H Aux h) := by
  intro X Y hXY
  ext a b
  have he := congrArg (fun Z : Operator (Basis (AdjoinFamily H Aux) S') =>
    Z ((liftBasis H Aux h).symm a) ((liftBasis H Aux h).symm b)) hXY
  simpa only [liftObservable_apply, Equiv.apply_symm_apply] using he

theorem lower_lift_state (h : IsLift S S') (ρ : QState (Basis H S)) :
    (lowerChannel H Aux h).mapState ((liftChannel H Aux h).mapState ρ) = ρ :=
  QState.ext (reindex_inverse_apply (liftBasis H Aux h) ρ.val)

theorem lift_lower_state (h : IsLift S S') (ρ : QState (Basis (AdjoinFamily H Aux) S')) :
    (liftChannel H Aux h).mapState ((lowerChannel H Aux h).mapState ρ) = ρ :=
  QState.ext (reindex_inverse_apply (liftBasis H Aux h).symm ρ.val)

theorem qchannel_ext {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Φ Ψ : QChannel A B} (h : Φ.toLinearMap = Ψ.toLinearMap) : Φ = Ψ := by
  cases Φ
  cases Ψ
  simp_all

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [Fintype Aux] [DecidableEq Aux] in
/-- Pasting retained and discarded coordinates commutes with the lift. -/
theorem liftBasis_paste (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S) (hTS' : T' ⊆ S')
    (a : Basis (AdjoinFamily H Aux) T') (z : Basis (AdjoinFamily H Aux) (S' \ T')) :
    liftBasis H Aux hS (paste hTS' a z) =
      paste hTS (liftBasis H Aux hT a) (liftBasis H Aux (hS.sdiff hT) z) := by
  funext j
  change paste hTS' a z ⟨some j.val, hS.some_mem.mpr j.property⟩ =
    paste hTS (liftBasis H Aux hT a) (liftBasis H Aux (hS.sdiff hT) z) j
  simp only [paste]
  by_cases hj : j.val ∈ T
  · rw [dite_eq_left (hT.some_mem.mpr hj), dite_eq_left hj]
    rfl
  · rw [dite_eq_right (fun h => hj (hT.some_mem.mp h)), dite_eq_right hj]
    rfl

/-- **Partial trace commutes with the lift.** -/
theorem restriction_liftObservable (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (X : Operator (Basis H S)) :
    (restriction hTS').toLinearMap (liftObservable H Aux hS X) =
      liftObservable H Aux hT ((restriction hTS).toLinearMap X) := by
  ext a b
  rw [restriction_apply, liftObservable_apply, restriction_apply]
  simp only [liftObservable_apply, liftBasis_paste hS hT hTS hTS']
  exact Fintype.sum_equiv (liftBasis H Aux (hS.sdiff hT)) _ _ (fun _ => rfl)

theorem restriction_comp_liftChannel (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') :
    (restriction hTS').comp (liftChannel H Aux hS) =
      (liftChannel H Aux hT).comp (restriction hTS) := by
  apply qchannel_ext
  ext1 X
  change (restriction hTS').toLinearMap ((liftChannel H Aux hS).toLinearMap X) =
    (liftChannel H Aux hT).toLinearMap ((restriction hTS).toLinearMap X)
  rw [liftChannel_apply, liftChannel_apply, restriction_liftObservable hS hT hTS hTS']

theorem restrictState_lift (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (ρ : QState (Basis H S)) :
    restrictState hTS' ((liftChannel H Aux hS).mapState ρ) =
      (liftChannel H Aux hT).mapState (restrictState hTS ρ) := by
  have h := congrArg (fun Φ : QChannel (Basis H S) (Basis (AdjoinFamily H Aux) T') =>
    Φ.mapState ρ) (restriction_comp_liftChannel (Aux := Aux) hS hT hTS hTS')
  simp only [QChannel.mapState_comp] at h
  exact h

theorem restrictState_lower (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (ρ : QState (Basis (AdjoinFamily H Aux) S')) :
    restrictState hTS ((lowerChannel H Aux hS).mapState ρ) =
      (lowerChannel H Aux hT).mapState (restrictState hTS' ρ) := by
  have h := restrictState_lift (Aux := Aux) hS hT hTS hTS' ((lowerChannel H Aux hS).mapState ρ)
  rw [lift_lower_state] at h
  rw [h, lower_lift_state]

/-- **Identity extension of observables commutes with the lift.** -/
theorem embedObservable_lift (hS : IsLift S S') (hT : IsLift T T') (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (P : Operator (Basis H T)) :
    embedObservable hTS' (liftObservable H Aux hT P) =
      liftObservable H Aux hS (embedObservable hTS P) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  have hY : Y = liftObservable H Aux hS
      (reindexStarAlgHom (liftBasis H Aux hS) Y) := by
    ext a b
    simp [liftObservable_apply]
  have htr {U : Finset Ω} {U' : Finset (Option Ω)} (hU : IsLift U U')
      (Z : Operator (Basis H U)) : (liftObservable H Aux hU Z).trace = Z.trace := by
    change (Z.submatrix _ _).trace = _
    exact Matrix.trace_submatrix_equiv _ _
  rw [embedObservable_eq_adjoint, trace_traceAdjointMap_mul, hY,
    restriction_liftObservable hS hT hTS hTS', ← map_mul, ← map_mul, htr, htr,
    embedObservable_eq_adjoint, trace_traceAdjointMap_mul]

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.liftBasis,
      ``ExtendibilityPaper.SectionTen.restriction_liftObservable,
      ``ExtendibilityPaper.SectionTen.restriction_comp_liftChannel,
      ``ExtendibilityPaper.SectionTen.restrictState_lower,
      ``ExtendibilityPaper.SectionTen.embedObservable_lift] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
