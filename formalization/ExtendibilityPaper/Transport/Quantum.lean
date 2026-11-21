import ExtendibilityPaper.Transport.Subdivision

/-!
# Genuine channels for the assembled comparisons

Every representative here is a `ChannelIso`: its forward and backward maps
are CPTP on all ambient operators, while inverse laws are only on the stated
constrained sets. No equality of ambient channels is asserted.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

variable {A B C : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {S : StateSet A} {T : StateSet B} {U : StateSet C}

/-- A CPTP realization of an equivalence in its forward direction. -/
def HasForwardCPTPRepresentative (e : S ≃ T) : Prop :=
  ∃ R : QChannel A B, ∀ ρ : S, R.mapState ρ.val = (e ρ).val

/-- Forward representatives for an equivalence and its inverse form an actual
channel isomorphism; the inverse equations only concern constrained states. -/
theorem HasForwardCPTPRepresentative.toChannelIso {e : S ≃ T}
    (he : HasForwardCPTPRepresentative e) (hi : HasForwardCPTPRepresentative e.symm) :
    ∃ R : ChannelIso S T, R.toEquiv = e := by
  obtain ⟨Φ, hΦ⟩ := he
  obtain ⟨Ψ, hΨ⟩ := hi
  let R : ChannelIso S T := {
    forward := Φ
    backward := Ψ
    forward_mem := fun ρ hρ ↦ by rw [hΦ ⟨ρ, hρ⟩]; exact (e ⟨ρ, hρ⟩).property
    backward_mem := fun τ hτ ↦ by rw [hΨ ⟨τ, hτ⟩]; exact (e.symm ⟨τ, hτ⟩).property
    backward_forward := fun ρ hρ ↦ by
      rw [hΦ ⟨ρ, hρ⟩, hΨ (e ⟨ρ, hρ⟩)]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨ρ, hρ⟩)
    forward_backward := fun τ hτ ↦ by
      rw [hΨ ⟨τ, hτ⟩, hΦ (e.symm ⟨τ, hτ⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨τ, hτ⟩) }
  refine ⟨R, ?_⟩
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  exact hΦ ρ

/-- An equivalence of constrained states has actual CPTP representatives in both directions. -/
def HasCPTPRepresentative (e : S ≃ T) : Prop := ∃ R : ChannelIso S T, R.toEquiv = e

namespace HasCPTPRepresentative

theorem refl (S : StateSet A) : HasCPTPRepresentative (Equiv.refl S) :=
  ⟨ChannelIso.refl S, by ext ρ; rfl⟩

theorem trans {e : S ≃ T} {f : T ≃ U}
    (he : HasCPTPRepresentative e) (hf : HasCPTPRepresentative f) :
    HasCPTPRepresentative (e.trans f) := by
  obtain ⟨R, rfl⟩ := he
  obtain ⟨Q, rfl⟩ := hf
  exact ⟨R.trans Q, by ext ρ; rfl⟩

theorem symm {e : S ≃ T} (he : HasCPTPRepresentative e) :
    HasCPTPRepresentative e.symm := by
  obtain ⟨R, rfl⟩ := he
  exact ⟨R.symm, rfl⟩

end HasCPTPRepresentative

namespace LocalTransport
variable {X : Type*} [TopologicalSpace X]
  {B : X → Type*} [∀ x, Fintype (B x)] [∀ x, DecidableEq (B x)]
  {S : ∀ x, StateSet (B x)}
  (L : LocalTransport X (fun x ↦ S x))
  (hlocal : ∀ x y (h : L.Near x y), HasCPTPRepresentative (L.identify h))

include hlocal

/-- Finite local comparison chains have CPTP representatives. -/
theorem Chain.hasCPTPRepresentative {x y : X} (p : L.Chain x y) :
    HasCPTPRepresentative p.toEquiv := by
  induction p with
  | nil x => exact HasCPTPRepresentative.refl (S x)
  | @cons x y z h p ih => exact (hlocal x y h).trans ih

theorem sequence_hasCPTPRepresentative (x : ℕ → X)
    (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ) :
    HasCPTPRepresentative (L.sequence x h n) := by
  induction n with
  | zero => exact HasCPTPRepresentative.refl (S (x 0))
  | succ n ih => exact ih.trans (hlocal _ _ (h n))

theorem sequenceBetween_hasCPTPRepresentative (x : ℕ → X)
    (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ)
    {a b : X} (ha : x 0 = a) (hb : x n = b) :
    HasCPTPRepresentative (L.sequenceBetween x h n ha hb) := by
  subst a b
  exact L.sequence_hasCPTPRepresentative hlocal x h n

/-- A continuous path acts by one finite composite of physical channels. -/
theorem along_hasCPTPRepresentative (γ : C(unitInterval, X)) :
    HasCPTPRepresentative (L.along γ) := by
  unfold along Subdivision.action
  exact L.sequenceBetween_hasCPTPRepresentative hlocal _ _ _ _ _

end LocalTransport
end ExtendibilityPaper.Transport
