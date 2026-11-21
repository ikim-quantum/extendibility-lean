import ExtendibilityPaper.Transport.Assignment
import ExtendibilityPaper.Quantum.ProtectedStateSet

/-!
# Protected readouts and transport on their fibres

A local comparison preserving one complete readout gives preservation by the
single, already chosen ambient path transport. The same forward and backward
physical channels then act on every prescribed readout fibre. The choice of
those channels has no prescribed-state argument. A readout may contain an
entire protected collar jointly with an arbitrary correlated spectator.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

universe u v w
variable {X : Type u} [TopologicalSpace X] {F : X → Type v} {K : Type w}

namespace LocalTransport
variable (L : LocalTransport X F) (readout : ∀ x, F x → K)
  (hlocal : ∀ x y (h : L.Near x y) (ρ : F x),
    readout y (L.identify h ρ) = readout x ρ)
include hlocal

/-- Finite assembly preserves any common readout respected by the local maps. -/
theorem sequence_preserves (x : ℕ → X)
    (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ) (ρ : F (x 0)) :
    readout (x n) (L.sequence x h n ρ) = readout (x 0) ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change readout (x (n + 1)) (L.identify (h n) (L.sequence x h n ρ)) = _
      rw [hlocal, ih]

/-- The finite preservation law with independently named endpoint fibres. -/
theorem sequenceBetween_preserves (x : ℕ → X)
    (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ)
    {a b : X} (ha : x 0 = a) (hb : x n = b) (ρ : F a) :
    readout b (L.sequenceBetween x h n ha hb ρ) = readout a ρ := by
  subst a b
  exact L.sequence_preserves readout hlocal x h n ρ

/-- The canonical ambient path action preserves every readout preserved locally. -/
theorem pathAction_preserves {a b : X} (p : Path a b) (ρ : F a) :
    readout b (L.pathAction p ρ) = readout a ρ := by
  let D := Classical.choice (L.subdivision_nonempty p.toContinuousMap)
  rw [L.pathAction_eq p D]
  exact L.sequenceBetween_preserves readout hlocal _ _ _ _ _ ρ

end LocalTransport

variable {X : Type*} [TopologicalSpace X]
  {B : X → Type*} [∀ x, Fintype (B x)] [∀ x, DecidableEq (B x)]
  {K : Type*} [Fintype K] [DecidableEq K]
  {S : ∀ x, StateSet (B x)}

namespace QuantumHomotopyTransport
variable (T : QuantumHomotopyTransport S) (readout : ∀ x, QChannel (B x) K)

/-- Preservation concerns the complete joint readout density on admitted states. -/
def PreservesReadout : Prop :=
  ∀ a b (p : Path a b) (ρ : QState (B a)), ρ ∈ S a →
    (readout b).mapState ((T.comparison p).forward.mapState ρ) = (readout a).mapState ρ

/-- Forward preservation and the constrained inverse law imply backward
preservation for the same chosen physical inverse channel. -/
theorem preservesReadout_backward (hT : T.PreservesReadout readout)
    {a b : X} (p : Path a b) (σ : QState (B b)) (hσ : σ ∈ S b) :
    (readout a).mapState ((T.comparison p).backward.mapState σ) = (readout b).mapState σ := by
  have h := hT a b p ((T.comparison p).backward.mapState σ)
    ((T.comparison p).backward_mem σ hσ)
  rw [(T.comparison p).forward_backward σ hσ] at h
  exact h.symm

/-- Restriction of one ambient assignment to a prescribed complete readout.
The physical representatives are literally the ambient representatives. -/
def onFiber (hT : T.PreservesReadout readout) (τ : QState K) :
    QuantumHomotopyTransport (fun x ↦ (S x).fiber (readout x) τ) where
  comparison p := (T.comparison p).onFiber (readout _) (readout _)
    (hT _ _ p) (T.preservesReadout_backward readout hT p) τ
  comparison_refl a := by
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact congrArg (fun e : S a ≃ S a ↦ (e ⟨ρ.val, ρ.property.1⟩).val)
      (T.comparison_refl a)
  comparison_trans p q := by
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact congrArg (fun e ↦ (e ⟨ρ.val, ρ.property.1⟩).val) (T.comparison_trans p q)
  comparison_symm p := by
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact congrArg (fun e ↦ (e ⟨ρ.val, ρ.property.1⟩).val) (T.comparison_symm p)
  comparison_homotopic h := by
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    exact congrArg (fun e ↦ (e ⟨ρ.val, ρ.property.1⟩).val) (T.comparison_homotopic h)

/-- No prescribed readout is used to select or modify the forward channel. -/
@[simp] theorem onFiber_forward (hT : T.PreservesReadout readout) (τ : QState K)
    {a b : X} (p : Path a b) :
    ((T.onFiber readout hT τ).comparison p).forward = (T.comparison p).forward := rfl

/-- No prescribed readout is used to select or modify the backward channel. -/
@[simp] theorem onFiber_backward (hT : T.PreservesReadout readout) (τ : QState K)
    {a b : X} (p : Path a b) :
    ((T.onFiber readout hT τ).comparison p).backward = (T.comparison p).backward := rfl

/-- Forgetting the protected-state constraint recovers the ambient action. -/
theorem onFiber_toEquiv (hT : T.PreservesReadout readout) (τ : QState K)
    {a b : X} (p : Path a b) (ρ : (S a).fiber (readout a) τ) :
    ⟨(((T.onFiber readout hT τ).comparison p).toEquiv ρ).val,
      (((T.onFiber readout hT τ).comparison p).toEquiv ρ).property.1⟩ =
    (T.comparison p).toEquiv ⟨ρ.val, ρ.property.1⟩ := rfl

end QuantumHomotopyTransport

namespace LocalTransport
variable (L : LocalTransport X (fun x ↦ S x))
  (hphysical : ∀ x y (h : L.Near x y), HasCPTPRepresentative (L.identify h))
  (readout : ∀ x, QChannel (B x) K)
  (hprotected : ∀ x y (h : L.Near x y) (ρ : S x),
    (readout y).mapState (L.identify h ρ).val = (readout x).mapState ρ.val)

/-- The ambient physical comparison realizes the previously constructed action. -/
theorem quantumHomotopyTransport_toEquiv {a b : X} (p : Path a b) :
    ((L.quantumHomotopyTransport hphysical).comparison p).toEquiv = L.pathAction p :=
  Classical.choose_spec (L.pathAction_hasCPTPRepresentative hphysical p)

include hprotected
/-- Local preservation proves preservation by the already chosen ambient channels. -/
theorem quantumHomotopyTransport_preservesReadout :
    (L.quantumHomotopyTransport hphysical).PreservesReadout readout := by
  intro a b p ρ hρ
  have h := L.pathAction_preserves (fun x σ ↦ (readout x).mapState σ.val) hprotected p ⟨ρ, hρ⟩
  have he := congrArg (fun e : S a ≃ S b ↦ (e ⟨ρ, hρ⟩).val)
    (L.quantumHomotopyTransport_toEquiv hphysical p)
  change ((L.quantumHomotopyTransport hphysical).comparison p).forward.mapState ρ =
    (L.pathAction p ⟨ρ, hρ⟩).val at he
  rw [he]
  exact h

/-- Coherent transport on every fixed-readout fibre, formed by restricting the
single ambient physical assignment chosen before `τ`. -/
def protectedHomotopyTransport (τ : QState K) :
    QuantumHomotopyTransport (fun x ↦ (S x).fiber (readout x) τ) :=
  (L.quantumHomotopyTransport hphysical).onFiber readout
    (L.quantumHomotopyTransport_preservesReadout hphysical readout hprotected) τ

@[simp] theorem protectedHomotopyTransport_forward (τ : QState K) {a b : X} (p : Path a b) :
    ((L.protectedHomotopyTransport hphysical readout hprotected τ).comparison p).forward =
      ((L.quantumHomotopyTransport hphysical).comparison p).forward := rfl

@[simp] theorem protectedHomotopyTransport_backward (τ : QState K) {a b : X} (p : Path a b) :
    ((L.protectedHomotopyTransport hphysical readout hprotected τ).comparison p).backward =
      ((L.quantumHomotopyTransport hphysical).comparison p).backward := rfl

/-- The protected action is exactly the ambient action after forgetting the
prescribed-readout constraint. -/
theorem protectedHomotopyTransport_toEquiv (τ : QState K) {a b : X}
    (p : Path a b) (ρ : (S a).fiber (readout a) τ) :
    ⟨(((L.protectedHomotopyTransport hphysical readout hprotected τ).comparison p).toEquiv ρ).val,
      (((L.protectedHomotopyTransport hphysical readout hprotected τ).comparison p).toEquiv ρ).property.1⟩ =
    L.pathAction p ⟨ρ.val, ρ.property.1⟩ := by
  change ((L.quantumHomotopyTransport hphysical).comparison p).toEquiv
    ⟨ρ.val, ρ.property.1⟩ = _
  rw [L.quantumHomotopyTransport_toEquiv hphysical p]

include hphysical

/-- The physical path assignment is chosen before the prescribed state. Every
fibre uses those exact same forward and backward channels, even if empty. -/
theorem exists_uniform_protected_transport :
    ∃ T : QuantumHomotopyTransport S, T.PreservesReadout readout ∧
      ∀ τ : QState K,
        ∃ Tτ : QuantumHomotopyTransport (fun x ↦ (S x).fiber (readout x) τ),
          ∀ a b (p : Path a b),
            (Tτ.comparison p).forward = (T.comparison p).forward ∧
            (Tτ.comparison p).backward = (T.comparison p).backward := by
  refine ⟨L.quantumHomotopyTransport hphysical,
    L.quantumHomotopyTransport_preservesReadout hphysical readout hprotected, ?_⟩
  intro τ
  exact ⟨L.protectedHomotopyTransport hphysical readout hprotected τ, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

end LocalTransport
end ExtendibilityPaper.Transport
